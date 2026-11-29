<#
.SYNOPSIS
Samples task CPU time, ancestry and current thread state on Windows.
.DESCRIPTION
With no PID, looks for Python and Rust commands identifiable as ShapezToolkit tasks.
Use -ProcessId for a relative command or a process from outside this repository.
LogPath displays the tail of an existing progress or Python traceback log.
.EXAMPLE
.\scripts\inspect_task.ps1 -ProcessId 12345 -LogPath .codex\tmp\task.log
#>
[CmdletBinding()]
param(
    [ValidateRange(1, 2147483647)]
    [int]$ProcessId,
    [ValidateRange(250, 5000)]
    [int]$SampleMilliseconds = 1000,
    [string]$LogPath
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$repoRoot = Split-Path -Parent $PSScriptRoot

function Read-Processes {
    $snapshot = @{}
    $properties = 'ProcessId', 'ParentProcessId', 'CreationDate', 'Name',
        'CommandLine', 'UserModeTime', 'KernelModeTime'
    foreach ($process in Get-CimInstance Win32_Process -Property $properties -OperationTimeoutSec 3) {
        $snapshot[[int]$process.ProcessId] = $process
    }
    return $snapshot
}

function Find-Tasks($snapshot) {
    if ($ProcessId) {
        if ($snapshot.ContainsKey($ProcessId)) { $ProcessId }
        return
    }
    foreach ($process in $snapshot.Values) {
        if ($process.Name -notmatch '^(pythonw?|py|rustc|cargo)\.exe$' -or !$process.CommandLine) { continue }
        $command = $process.CommandLine.Replace('/', '\')
        if ($command.IndexOf("$repoRoot\", [StringComparison]::OrdinalIgnoreCase) -ge 0 -or
            $command -match '(?i)(?:^|[\s"\\])(?:\.codex\\(?:tests|tmp)\\|shapez[12]_(?:tmam|mods|puzzles)\b|scripts\\trace_python_task\.py\b)') {
            [int]$process.ProcessId
        }
    }
}

function Find-Family($snapshot, [int[]]$roots) {
    $family = [Collections.Generic.HashSet[int]]::new()
    $pending = [Collections.Generic.Queue[int]]::new()
    foreach ($root in $roots) { $pending.Enqueue($root) }
    while ($pending.Count) {
        $id = $pending.Dequeue()
        if (!$family.Add($id)) { continue }
        $parent = $snapshot[$id]
        foreach ($child in $snapshot.Values) {
            if ($child.ParentProcessId -eq $id -and $child.CreationDate -ge $parent.CreationDate) {
                $pending.Enqueue([int]$child.ProcessId)
            }
        }
    }
    return $family
}

function Format-Ancestry($snapshot, $process) {
    $chain = [Collections.Generic.List[string]]::new()
    $seen = [Collections.Generic.HashSet[int]]::new()
    while ($seen.Add([int]$process.ProcessId)) {
        $chain.Add(('{0}({1})' -f $process.Name, $process.ProcessId))
        $parentId = [int]$process.ParentProcessId
        if (!$parentId) { break }
        $parent = $snapshot[$parentId]
        if ($null -eq $parent) {
            $chain.Add("parent PID $parentId absent")
            break
        }
        # A reused PID can point to a process that started after its alleged child.
        if ($parent.CreationDate -gt $process.CreationDate) {
            $chain.Add("parent PID $parentId reused")
            break
        }
        $process = $parent
    }
    return $chain -join ' <- '
}

function Read-ThreadStates([int]$id, [datetime]$created) {
    $process = Get-Process -Id $id -ErrorAction SilentlyContinue
    if ($null -eq $process) { return 'process exited after sampling' }
    try {
        if ([Math]::Abs(($process.StartTime - $created).TotalSeconds) -gt 1) {
            return 'PID reused after sampling'
        }
        $states = foreach ($thread in $process.Threads) {
            try {
                $state = $thread.ThreadState
                if ($state -eq [Diagnostics.ThreadState]::Wait) { "Wait/$($thread.WaitReason)" }
                else { [string]$state }
            }
            catch { 'unavailable' }
        }
        return (($states | Group-Object -NoElement | Sort-Object Name | ForEach-Object { "$($_.Name) x$($_.Count)" }) -join ', ')
    }
    catch { return "thread state unavailable ($($_.Exception.Message))" }
    finally { $process.Dispose() }
}

$clock = [Diagnostics.Stopwatch]::StartNew()
$before = Read-Processes
$firstFinished = $clock.Elapsed.TotalSeconds
Start-Sleep -Milliseconds $SampleMilliseconds
$secondStarted = $clock.Elapsed.TotalSeconds
$after = Read-Processes
$seconds = ($secondStarted + $clock.Elapsed.TotalSeconds - $firstFinished) / 2
$now = Get-Date
$beforeIds = @(Find-Family $before @(Find-Tasks $before))
$afterIds = @(Find-Family $after @(Find-Tasks $after))
$ids = @($beforeIds + $afterIds | Sort-Object -Unique)

if (!$ids.Count) {
    if ($ProcessId) { Write-Output "PID $ProcessId was absent in both snapshots." }
    else { Write-Output 'No matching project process. Use -ProcessId for a task whose command does not identify the repository.' }
}
foreach ($id in $ids) {
    $old = $before[$id]
    $current = $after[$id]
    if ($null -eq $current -or ($null -ne $old -and $old.CreationDate -ne $current.CreationDate)) {
        Write-Output ("{0} ({1}) exited during sampling." -f $old.Name, $id)
        if ($null -ne $current) { Write-Output "PID $id was reused during sampling." }
        continue
    }
    $label = $current.Name
    if ($current.CommandLine -match '(?:^|\s)-m\s+"?([\w.]+)' -or
        $current.CommandLine -match '(?:^|[\s\\/"''])([^\\/\s"'']+\.py)(?=$|[\s"''])') {
        $label += " $($Matches[1])"
    }
    $cpuTicks = [long]$current.UserModeTime + [long]$current.KernelModeTime
    $age = $now - $current.CreationDate
    Write-Output ('{0} (PID {1}) started {2:yyyy-MM-dd HH:mm:ss}, age {3:c}, total CPU {4:F3}s' -f
        $label, $id, $current.CreationDate, $age, ($cpuTicks / 1e7))
    if ($null -ne $old) {
        $delta = ($cpuTicks - [long]$old.UserModeTime - [long]$old.KernelModeTime) / 1e7
        Write-Output ('  CPU {0:F3}s over {1:F2}s ({2:P1} of one logical CPU)' -f $delta, $seconds, ($delta / $seconds))
    }
    else { Write-Output '  Process started between snapshots.' }
    Write-Output "  Ancestry $(Format-Ancestry $after $current)"
    Write-Output "  Threads  $(Read-ThreadStates $id $current.CreationDate)"
}

if ($LogPath) {
    $log = Get-Item -LiteralPath $LogPath
    Write-Output ('Log tail ({0}, updated {1:yyyy-MM-dd HH:mm:ss})' -f $log.FullName, $log.LastWriteTime)
    Get-Content -LiteralPath $log.FullName -Encoding UTF8 -Tail 32
}
