"""本机高负载作业 FIFO 排队与 5 分钟硬超时调度器。"""

from __future__ import annotations

import argparse
import ctypes
from ctypes import wintypes
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
from typing import Any, BinaryIO, TextIO
import uuid

REPO_ROOT = Path(__file__).resolve().parent.parent
MAX_TIMEOUT_SECONDS = 300
DEFAULT_TIMEOUT_SECONDS = 300
MAX_HISTORY_RECORDS = 200
DEFAULT_JOB_CPU_CAP_PERCENT = 55
MAX_SYSTEM_CPU_PERCENT = 90.0
CPU_OVERLOAD_GRACE_SECONDS = 3.0
DEFAULT_CHILD_THREADS = 2
_STILL_ACTIVE = 259
_PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
_PROCESS_TERMINATE = 0x0001
_JOB_OBJECT_EXTENDED_LIMIT_INFORMATION = 9
_JOB_OBJECT_CPU_RATE_CONTROL_INFORMATION = 15
_JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x2000
_JOB_OBJECT_CPU_RATE_CONTROL_ENABLE = 0x1
_JOB_OBJECT_CPU_RATE_CONTROL_HARD_CAP = 0x4
_TH32CS_SNAPPROCESS = 0x2
_PROCESS_COMMAND_LINE_INFORMATION = 60
_FILETIME_EPOCH_DIFF = 11644473600.0
_HEAVY_EXECUTABLES = frozenset(
    {
        'python.exe',
        'pythonw.exe',
        'py.exe',
        'lake.exe',
        'lean.exe',
        'leanc.exe',
        'rustc.exe',
        'cargo.exe',
        'typst.exe',
    }
)
_REPO_HEAVY_MARKERS = (
    'shapez2_tmam',
    'shapez1_tmam',
    'shapez1_mods',
    'shapez1_puzzles',
    '.codex\\tests\\',
    '.codex\\tmp\\',
    'scripts\\trace_python_task.py',
)
_IGNORED_PROCESS_MARKERS = (
    'heavy_queue.py',
    'inspect_task.ps1',
    'codex_gc.ps1',
    'maibot-',
    'run_dashboard.py',
    'runner_main',
    'pidesk',
    'antigravity-token-dashboard',
)

if sys.platform == 'win32':
    import msvcrt


class QueuePaths:
    """排队目录及各状态文件路径集合。"""

    def __init__(self, root: Path | None = None) -> None:
        env_root = os.environ.get('SHAPEZ_HEAVY_QUEUE_DIR')
        self.root = (root or (Path(env_root) if env_root else REPO_ROOT / '.codex' / 'tmp' / 'heavy-queue')).resolve()
        self.queue_dir = self.root / 'queue'
        self.history_dir = self.root / 'history'
        self.logs_dir = self.root / 'logs'
        self.active_file = self.root / 'active.json'
        self.seq_file = self.root / 'seq.txt'
        self.meta_lock = self.root / 'meta.lock'
        self.active_lock = self.root / 'active.lock'
        self.dispatcher_lock = self.root / 'dispatcher.lock'

    def ensure(self) -> None:
        self.root.mkdir(parents=True, exist_ok=True)
        self.queue_dir.mkdir(parents=True, exist_ok=True)
        self.history_dir.mkdir(parents=True, exist_ok=True)
        self.logs_dir.mkdir(parents=True, exist_ok=True)

    def ticket_path(self, seq: int, job_id: str) -> Path:
        return self.queue_dir / f'{seq:06d}-{job_id}.json'

    def cancel_path(self, seq: int, job_id: str) -> Path:
        return self.queue_dir / f'{seq:06d}-{job_id}.cancel'

    def history_path(self, seq: int, job_id: str) -> Path:
        return self.history_dir / f'{seq:06d}-{job_id}.json'

    def default_log_path(self, seq: int, job_id: str) -> Path:
        return self.logs_dir / f'{seq:06d}-{job_id}.log'


class FileLock:
    """跨进程非阻塞/阻塞 OS 文件锁。"""

    def __init__(self, path: Path) -> None:
        self.path = path
        self.fd: int | None = None

    def _open_fd(self) -> int:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        flags = os.O_CREAT | os.O_RDWR
        fd = os.open(self.path, flags)
        os.set_inheritable(fd, False)
        if os.fstat(fd).st_size == 0:
            os.lseek(fd, 0, os.SEEK_SET)
            os.write(fd, b'0')
        return fd

    def _lock_once(self, fd: int) -> None:
        if sys.platform == 'win32':
            os.lseek(fd, 0, os.SEEK_SET)
            msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
        else:
            import fcntl

            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)

    def _unlock_fd(self, fd: int) -> None:
        if sys.platform == 'win32':
            os.lseek(fd, 0, os.SEEK_SET)
            msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
        else:
            import fcntl

            fcntl.flock(fd, fcntl.LOCK_UN)

    def try_acquire(self) -> bool:
        if self.fd is not None:
            return True
        fd = self._open_fd()
        try:
            self._lock_once(fd)
        except OSError:
            os.close(fd)
            return False
        self.fd = fd
        return True

    def acquire(self, poll_interval: float = 0.05) -> None:
        while not self.try_acquire():
            time.sleep(poll_interval)

    def release(self) -> None:
        fd = self.fd
        if fd is None:
            return
        self.fd = None
        try:
            self._unlock_fd(fd)
        except OSError:
            pass
        finally:
            try:
                os.close(fd)
            except OSError:
                pass

    def __enter__(self) -> FileLock:
        self.acquire()
        return self

    def __exit__(self, exc_type: object, exc: object, tb: object) -> None:
        self.release()


def _now_iso() -> str:
    return time.strftime('%Y-%m-%dT%H:%M:%S%z')


def _format_duration(seconds: float) -> str:
    total = max(0, int(round(seconds)))
    minutes, secs = divmod(total, 60)
    hours, minutes = divmod(minutes, 60)
    if hours:
        return f'{hours}h{minutes:02d}m{secs:02d}s'
    if minutes:
        return f'{minutes}m{secs:02d}s'
    return f'{secs}s'


def _read_json(path: Path) -> dict[str, Any] | None:
    for attempt in range(5):
        try:
            raw = path.read_text(encoding='utf-8')
        except FileNotFoundError:
            return None
        except PermissionError:
            if attempt == 4:
                return None
            time.sleep(0.02)
            continue
        except OSError:
            return None
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            return None
        return data if isinstance(data, dict) else None
    return None


def _write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f'{path.name}.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp')
    data = json.dumps(payload, ensure_ascii=False, indent=2) + '\n'
    with tmp.open('w', encoding='utf-8') as handle:
        handle.write(data)
        handle.flush()
        os.fsync(handle.fileno())
    for attempt in range(5):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:
            if attempt == 4:
                raise
            time.sleep(0.02)


def _unlink_quiet(path: Path) -> None:
    try:
        path.unlink()
    except OSError:
        pass


if sys.platform == 'win32':

    class _FILETIME(ctypes.Structure):
        _fields_ = [('dwLowDateTime', wintypes.DWORD), ('dwHighDateTime', wintypes.DWORD)]

    class _UNICODE_STRING(ctypes.Structure):
        _fields_ = [
            ('Length', wintypes.USHORT),
            ('MaximumLength', wintypes.USHORT),
            ('Buffer', ctypes.c_wchar_p),
        ]

    class _PROCESSENTRY32W(ctypes.Structure):
        _fields_ = [
            ('dwSize', wintypes.DWORD),
            ('cntUsage', wintypes.DWORD),
            ('th32ProcessID', wintypes.DWORD),
            ('th32DefaultHeapID', ctypes.c_void_p),
            ('th32ModuleID', wintypes.DWORD),
            ('cntThreads', wintypes.DWORD),
            ('th32ParentProcessID', wintypes.DWORD),
            ('pcPriClassBase', ctypes.c_long),
            ('dwFlags', wintypes.DWORD),
            ('szExeFile', wintypes.WCHAR * 260),
        ]

    class _JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
        _fields_ = [
            ('PerProcessUserTimeLimit', ctypes.c_int64),
            ('PerJobUserTimeLimit', ctypes.c_int64),
            ('LimitFlags', wintypes.DWORD),
            ('MinimumWorkingSetSize', ctypes.c_size_t),
            ('MaximumWorkingSetSize', ctypes.c_size_t),
            ('ActiveProcessLimit', wintypes.DWORD),
            ('Affinity', ctypes.c_size_t),
            ('PriorityClass', wintypes.DWORD),
            ('SchedulingClass', wintypes.DWORD),
        ]

    class _IO_COUNTERS(ctypes.Structure):
        _fields_ = [
            (name, ctypes.c_uint64)
            for name in (
                'ReadOperationCount',
                'WriteOperationCount',
                'OtherOperationCount',
                'ReadTransferCount',
                'WriteTransferCount',
                'OtherTransferCount',
            )
        ]

    class _JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
        _fields_ = [
            ('BasicLimitInformation', _JOBOBJECT_BASIC_LIMIT_INFORMATION),
            ('IoInfo', _IO_COUNTERS),
            ('ProcessMemoryLimit', ctypes.c_size_t),
            ('JobMemoryLimit', ctypes.c_size_t),
            ('PeakProcessMemoryUsed', ctypes.c_size_t),
            ('PeakJobMemoryUsed', ctypes.c_size_t),
        ]

    class _JOBOBJECT_CPU_RATE_CONTROL_INFORMATION(ctypes.Structure):
        _fields_ = [
            ('ControlFlags', wintypes.DWORD),
            ('CpuRate', wintypes.DWORD),
        ]

    def _win32_apis():
        kernel32 = ctypes.WinDLL('kernel32', use_last_error=True)
        ntdll = ctypes.WinDLL('ntdll', use_last_error=True)

        kernel32.OpenProcess.restype = wintypes.HANDLE
        kernel32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
        kernel32.GetExitCodeProcess.restype = wintypes.BOOL
        kernel32.GetExitCodeProcess.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
        kernel32.GetProcessTimes.restype = wintypes.BOOL
        kernel32.GetProcessTimes.argtypes = [
            wintypes.HANDLE,
            ctypes.POINTER(_FILETIME),
            ctypes.POINTER(_FILETIME),
            ctypes.POINTER(_FILETIME),
            ctypes.POINTER(_FILETIME),
        ]
        kernel32.GetSystemTimes.restype = wintypes.BOOL
        kernel32.GetSystemTimes.argtypes = [
            ctypes.POINTER(_FILETIME),
            ctypes.POINTER(_FILETIME),
            ctypes.POINTER(_FILETIME),
        ]
        kernel32.TerminateProcess.restype = wintypes.BOOL
        kernel32.TerminateProcess.argtypes = [wintypes.HANDLE, wintypes.UINT]
        kernel32.CloseHandle.restype = wintypes.BOOL
        kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
        kernel32.CreateToolhelp32Snapshot.restype = wintypes.HANDLE
        kernel32.CreateToolhelp32Snapshot.argtypes = [wintypes.DWORD, wintypes.DWORD]
        kernel32.Process32FirstW.restype = wintypes.BOOL
        kernel32.Process32FirstW.argtypes = [wintypes.HANDLE, ctypes.POINTER(_PROCESSENTRY32W)]
        kernel32.Process32NextW.restype = wintypes.BOOL
        kernel32.Process32NextW.argtypes = [wintypes.HANDLE, ctypes.POINTER(_PROCESSENTRY32W)]
        kernel32.CreateJobObjectW.restype = wintypes.HANDLE
        kernel32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR]
        kernel32.SetInformationJobObject.restype = wintypes.BOOL
        kernel32.SetInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD]
        kernel32.AssignProcessToJobObject.restype = wintypes.BOOL
        kernel32.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
        kernel32.TerminateJobObject.restype = wintypes.BOOL
        kernel32.TerminateJobObject.argtypes = [wintypes.HANDLE, wintypes.UINT]

        ntdll.NtQueryInformationProcess.restype = ctypes.c_long
        ntdll.NtQueryInformationProcess.argtypes = [
            wintypes.HANDLE,
            ctypes.c_ulong,
            ctypes.c_void_p,
            ctypes.c_ulong,
            ctypes.POINTER(ctypes.c_ulong),
        ]
        return kernel32, ntdll


def _filetime_to_int(ft: _FILETIME) -> int:
    return (int(ft.dwHighDateTime) << 32) | int(ft.dwLowDateTime)


def filetime_age_seconds(filetime: int) -> float:
    if filetime <= 0:
        return 0.0
    unix_secs = filetime / 10_000_000.0 - _FILETIME_EPOCH_DIFF
    return max(0.0, time.time() - unix_secs)


def get_process_creation_time(pid: int) -> int | None:
    if pid <= 0:
        return None
    if sys.platform != 'win32':
        try:
            os.kill(pid, 0)
        except OSError:
            return None
        return -1

    kernel32, _ = _win32_apis()
    handle = kernel32.OpenProcess(_PROCESS_QUERY_LIMITED_INFORMATION, False, pid)
    if not handle:
        err = ctypes.get_last_error()
        return -1 if err == 5 else None
    try:
        exit_code = wintypes.DWORD()
        if not kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code)) or exit_code.value != _STILL_ACTIVE:
            return None
        ct, et, kt, ut = _FILETIME(), _FILETIME(), _FILETIME(), _FILETIME()
        if not kernel32.GetProcessTimes(handle, ctypes.byref(ct), ctypes.byref(et), ctypes.byref(kt), ctypes.byref(ut)):
            return -1
        return _filetime_to_int(ct)
    finally:
        kernel32.CloseHandle(handle)


def is_process_alive(pid: int, expected_created: int | None = None) -> bool:
    actual = get_process_creation_time(pid)
    if actual is None:
        return False
    if expected_created is not None and expected_created > 0 and actual > 0:
        return actual == expected_created
    return True


def _query_process_details(
    kernel32: ctypes.WinDLL,
    ntdll: ctypes.WinDLL,
    pid: int,
) -> tuple[int, str] | None:
    handle = kernel32.OpenProcess(_PROCESS_QUERY_LIMITED_INFORMATION, False, pid)
    if not handle:
        return None
    try:
        exit_code = wintypes.DWORD()
        if not kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code)) or exit_code.value != _STILL_ACTIVE:
            return None
        ct, et, kt, ut = _FILETIME(), _FILETIME(), _FILETIME(), _FILETIME()
        created = 0
        if kernel32.GetProcessTimes(handle, ctypes.byref(ct), ctypes.byref(et), ctypes.byref(kt), ctypes.byref(ut)):
            created = _filetime_to_int(ct)
        cmd = ''
        ret_len = wintypes.ULONG(0)
        ntdll.NtQueryInformationProcess(handle, _PROCESS_COMMAND_LINE_INFORMATION, None, 0, ctypes.byref(ret_len))
        if ret_len.value:
            buf = ctypes.create_string_buffer(ret_len.value)
            status = ntdll.NtQueryInformationProcess(
                handle,
                _PROCESS_COMMAND_LINE_INFORMATION,
                buf,
                ret_len.value,
                ctypes.byref(ret_len),
            )
            if status == 0:
                us = _UNICODE_STRING.from_buffer_copy(buf)
                if us.Buffer and us.Length:
                    cmd = ctypes.wstring_at(us.Buffer, us.Length // 2)
        return created, cmd
    finally:
        kernel32.CloseHandle(handle)


def scan_windows_processes() -> dict[int, dict[str, Any]]:
    """快速枚举当前 Windows 进程表及其命令行（仅对目标可执行文件查询详情）。"""
    if sys.platform != 'win32':
        return {}
    kernel32, ntdll = _win32_apis()
    snap = kernel32.CreateToolhelp32Snapshot(_TH32CS_SNAPPROCESS, 0)
    if not snap or snap == wintypes.HANDLE(-1).value:
        return {}
    procs: dict[int, dict[str, Any]] = {}
    pe = _PROCESSENTRY32W()
    pe.dwSize = ctypes.sizeof(_PROCESSENTRY32W)
    try:
        if not kernel32.Process32FirstW(snap, ctypes.byref(pe)):
            return procs
        while True:
            pid = int(pe.th32ProcessID)
            ppid = int(pe.th32ParentProcessID)
            name = str(pe.szExeFile).lower()
            created = 0
            cmd = ''
            if name in _HEAVY_EXECUTABLES:
                details = _query_process_details(kernel32, ntdll, pid)
                if details is None:
                    if not kernel32.Process32NextW(snap, ctypes.byref(pe)):
                        break
                    continue
                created, cmd = details
            procs[pid] = {
                'pid': pid,
                'ppid': ppid,
                'name': name,
                'created': created,
                'cmd': cmd,
            }
            if not kernel32.Process32NextW(snap, ctypes.byref(pe)):
                break
    finally:
        kernel32.CloseHandle(snap)
    return procs


def _is_repo_heavy_command(name: str, cmd: str, repo_norm: str) -> bool:
    if name not in _HEAVY_EXECUTABLES or not cmd:
        return False
    norm = cmd.replace('/', '\\').lower()
    if any(marker in norm for marker in _IGNORED_PROCESS_MARKERS):
        return False
    if repo_norm in norm:
        return True
    if any(marker in norm for marker in _REPO_HEAVY_MARKERS):
        return True
    if name in ('lake.exe', 'lean.exe', 'leanc.exe') and 'tmam' in norm:
        return True
    return False


def _ancestor_pids(procs: dict[int, dict[str, Any]], start_pid: int) -> set[int]:
    result: set[int] = set()
    cur = start_pid
    while cur and cur not in result:
        result.add(cur)
        entry = procs.get(cur)
        if entry is None:
            break
        ppid = int(entry['ppid'])  # type: ignore[arg-type]
        parent = procs.get(ppid)
        if parent is None:
            break
        cur_created = int(entry['created'])  # type: ignore[arg-type]
        par_created = int(parent['created'])  # type: ignore[arg-type]
        if cur_created and par_created and par_created > cur_created:
            break
        cur = ppid
    return result


def _collect_subtree(procs: dict[int, dict[str, Any]], root_pid: int) -> list[int]:
    children: dict[int, list[int]] = {}
    for pid, entry in procs.items():
        ppid = int(entry['ppid'])  # type: ignore[arg-type]
        children.setdefault(ppid, []).append(pid)
    seen: list[int] = []
    seen_set: set[int] = set()
    queue = [root_pid]
    while queue:
        cur = queue.pop(0)
        if cur in seen_set or cur not in procs:
            continue
        seen_set.add(cur)
        seen.append(cur)
        cur_created = int(procs[cur]['created'])  # type: ignore[arg-type]
        for child_pid in children.get(cur, ()):
            child_created = int(procs[child_pid]['created'])  # type: ignore[arg-type]
            if cur_created and child_created and child_created < cur_created:
                continue
            queue.append(child_pid)
    return seen


def find_external_heavy_groups(paths: QueuePaths, extra_exclude_pids: set[int] | None = None) -> list[dict[str, Any]]:
    """识别未纳入 heavy_queue 管理的本仓库高负载进程树。"""
    if sys.platform != 'win32':
        return []
    procs = scan_windows_processes()
    repo_norm = (str(REPO_ROOT).replace('/', '\\').rstrip('\\') + '\\').lower()

    excluded: set[int] = set(extra_exclude_pids or ())
    excluded |= _ancestor_pids(procs, os.getpid())

    # 排除当前 queue 正在托管或本身就是 heavy_queue.py 的进程树
    active = _read_json(paths.active_file)
    if active:
        for key in ('runner_pid', 'child_pid', 'waiter_pid'):
            val = active.get(key)
            if isinstance(val, int) and val > 0:
                excluded |= set(_collect_subtree(procs, val))
    for pid, entry in procs.items():
        cmd_lower = str(entry['cmd']).replace('/', '\\').lower()
        if 'heavy_queue.py' in cmd_lower:
            excluded |= set(_collect_subtree(procs, pid))

    matched_pids = {
        pid
        for pid, entry in procs.items()
        if pid not in excluded and _is_repo_heavy_command(str(entry['name']), str(entry['cmd']), repo_norm)
    }
    if not matched_pids:
        return []

    roots: list[int] = []
    for pid in sorted(matched_pids):
        anc = _ancestor_pids(procs, pid) - {pid}
        if not (anc & matched_pids):
            roots.append(pid)

    groups: list[dict[str, Any]] = []
    for root_pid in roots:
        tree_pids = _collect_subtree(procs, root_pid)
        ages = [filetime_age_seconds(int(procs[p]['created'])) for p in tree_pids if int(procs[p]['created']) > 0]  # type: ignore[arg-type]
        root_entry = procs[root_pid]
        groups.append(
            {
                'root_pid': root_pid,
                'pids': tree_pids,
                'name': root_entry['name'],
                'command': root_entry['cmd'],
                'age_seconds': max(ages) if ages else 0.0,
            }
        )
    groups.sort(key=lambda item: float(item['age_seconds']), reverse=True)  # type: ignore[arg-type]
    return groups


def terminate_pid_tree(root_pid: int, all_pids: list[int] | None = None) -> list[int]:
    """强制结束目标进程树（先 taskkill /T /F，再逐 PID 兜底）。"""
    killed: list[int] = []
    if sys.platform != 'win32':
        for pid in reversed(all_pids or [root_pid]):
            try:
                os.kill(pid, 9)
                killed.append(pid)
            except OSError:
                pass
        return killed

    creationflags = getattr(subprocess, 'CREATE_NO_WINDOW', 0)
    subprocess.run(
        ['taskkill', '/T', '/F', '/PID', str(root_pid)],
        capture_output=True,
        text=True,
        creationflags=creationflags,
        check=False,
    )
    kernel32, _ = _win32_apis()
    for pid in reversed(all_pids or [root_pid]):
        if get_process_creation_time(pid) is None:
            killed.append(pid)
            continue
        handle = kernel32.OpenProcess(_PROCESS_TERMINATE, False, pid)
        if handle:
            try:
                if kernel32.TerminateProcess(handle, 124):
                    killed.append(pid)
            finally:
                kernel32.CloseHandle(handle)
    return killed


def _read_tickets(paths: QueuePaths) -> list[dict[str, Any]]:
    tickets: list[dict[str, Any]] = []
    if not paths.queue_dir.is_dir():
        return tickets
    for path in sorted(paths.queue_dir.glob('*.json')):
        data = _read_json(path)
        if data is not None and isinstance(data.get('seq'), int) and isinstance(data.get('job_id'), str):
            tickets.append(data)
    tickets.sort(key=lambda item: (int(item['seq']), str(item['job_id'])))  # type: ignore[arg-type]
    return tickets


def _read_history(paths: QueuePaths, limit: int | None = None) -> list[dict[str, Any]]:
    if not paths.history_dir.is_dir():
        return []
    files = sorted(paths.history_dir.glob('*.json'))
    if limit is not None and limit >= 0:
        files = files[-limit:] if limit else []
    records: list[dict[str, Any]] = []
    for path in files:
        data = _read_json(path)
        if data is not None:
            records.append(data)
    return records


def _prune_history(paths: QueuePaths) -> None:
    if not paths.history_dir.is_dir():
        return
    files = sorted(paths.history_dir.glob('*.json'))
    excess = len(files) - MAX_HISTORY_RECORDS
    if excess > 0:
        for old_path in files[:excess]:
            _unlink_quiet(old_path)


def _archive_ticket(paths: QueuePaths, ticket: dict[str, Any], state: str, exit_code: int, note: str = '') -> None:
    seq = int(ticket['seq'])  # type: ignore[arg-type]
    job_id = str(ticket['job_id'])
    record = dict(ticket)
    record['state'] = state
    record['exit_code'] = exit_code
    record['finished_at'] = _now_iso()
    if note:
        record['note'] = note
    _write_json(paths.history_path(seq, job_id), record)
    _unlink_quiet(paths.ticket_path(seq, job_id))
    _unlink_quiet(paths.cancel_path(seq, job_id))
    _prune_history(paths)


def _find_history_record(paths: QueuePaths, job_id: str) -> dict[str, Any] | None:
    if not paths.history_dir.is_dir():
        return None
    for path in sorted(paths.history_dir.glob(f'*-{job_id}.json')):
        data = _read_json(path)
        if data is not None and data.get('job_id') == job_id:
            return data
    return None


def _next_seq(paths: QueuePaths) -> int:
    cur = 0
    try:
        text = paths.seq_file.read_text(encoding='utf-8').strip()
        if text:
            cur = int(text)
    except (OSError, ValueError):
        cur = 0
    nxt = cur + 1
    tmp = paths.seq_file.with_name(f'seq.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp')
    tmp.write_text(f'{nxt}\n', encoding='utf-8')
    os.replace(tmp, paths.seq_file)
    return nxt


def _cleanup_stale_locked(paths: QueuePaths) -> None:
    """在持有 active.lock 且已获取 meta.lock 时清理已失效的残留记录。"""
    active = _read_json(paths.active_file)
    if active is not None:
        seq = active.get('seq')
        job_id = active.get('job_id')
        if isinstance(seq, int) and isinstance(job_id, str):
            ticket = _read_json(paths.ticket_path(seq, job_id))
            if ticket is not None:
                _archive_ticket(paths, ticket, 'abandoned', 125, '调度进程异常退出')
        _unlink_quiet(paths.active_file)

    for ticket in _read_tickets(paths):
        seq = int(ticket['seq'])  # type: ignore[arg-type]
        job_id = str(ticket['job_id'])
        if paths.cancel_path(seq, job_id).exists():
            _archive_ticket(paths, ticket, 'cancelled', 130, '在排队阶段被取消')
            continue
        if ticket.get('state') == 'running':
            _archive_ticket(paths, ticket, 'abandoned', 125, '运行状态残留被回收')
            continue
        if ticket.get('mode') == 'foreground':
            wpid = ticket.get('waiter_pid')
            wcreated = ticket.get('waiter_created')
            if isinstance(wpid, int) and not is_process_alive(wpid, wcreated if isinstance(wcreated, int) else None):
                _archive_ticket(paths, ticket, 'abandoned', 125, '前台等待进程已退出')


def _spawn_dispatcher(paths: QueuePaths) -> None:
    env = os.environ.copy()
    env['SHAPEZ_HEAVY_QUEUE_DIR'] = str(paths.root)
    creationflags = 0
    if sys.platform == 'win32':
        creationflags = (
            getattr(subprocess, 'CREATE_NEW_PROCESS_GROUP', 0)
            | getattr(subprocess, 'DETACHED_PROCESS', 0)
            | getattr(subprocess, 'CREATE_NO_WINDOW', 0)
        )
    subprocess.Popen(
        [sys.executable, str(Path(__file__).resolve()), '_drain'],
        cwd=str(REPO_ROOT),
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        close_fds=True,
        creationflags=creationflags,
    )


def _create_kill_on_close_job(cpu_cap_percent: int = DEFAULT_JOB_CPU_CAP_PERCENT) -> int | None:
    if sys.platform != 'win32':
        return None
    kernel32, _ = _win32_apis()
    job = kernel32.CreateJobObjectW(None, None)
    if not job:
        return None
    info = _JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
    info.BasicLimitInformation.LimitFlags = _JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    if not kernel32.SetInformationJobObject(
        job,
        _JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
        ctypes.byref(info),
        ctypes.sizeof(info),
    ):
        kernel32.CloseHandle(job)
        return None
    cap = max(10, min(85, int(cpu_cap_percent)))
    rate_info = _JOBOBJECT_CPU_RATE_CONTROL_INFORMATION()
    rate_info.ControlFlags = _JOB_OBJECT_CPU_RATE_CONTROL_ENABLE | _JOB_OBJECT_CPU_RATE_CONTROL_HARD_CAP
    rate_info.CpuRate = cap * 100
    # 某些受限环境若不支持 CPU 速率控制则静默降级，仍保留 90% 看门狗与线程限制
    kernel32.SetInformationJobObject(
        job,
        _JOB_OBJECT_CPU_RATE_CONTROL_INFORMATION,
        ctypes.byref(rate_info),
        ctypes.sizeof(rate_info),
    )
    return int(job)


def _read_system_times() -> tuple[int, int] | None:
    """返回 (idle_ticks, total_ticks)，用于计算全系统 CPU 占比。"""
    if sys.platform != 'win32':
        return None
    kernel32, _ = _win32_apis()
    idle = _FILETIME()
    kernel = _FILETIME()
    user = _FILETIME()
    if not kernel32.GetSystemTimes(ctypes.byref(idle), ctypes.byref(kernel), ctypes.byref(user)):
        return None
    idle_t = _filetime_to_int(idle)
    total_t = _filetime_to_int(kernel) + _filetime_to_int(user)
    return idle_t, total_t


def _build_child_env() -> dict[str, str]:
    """为高负载子进程注入线程数上限，防止单作业吃满整机 CPU 导致卡顿。"""
    env = os.environ.copy()
    cap_str = str(DEFAULT_CHILD_THREADS)
    for key in (
        'LEAN_NUM_THREADS',
        'RAYON_NUM_THREADS',
        'OMP_NUM_THREADS',
        'MKL_NUM_THREADS',
        'OPENBLAS_NUM_THREADS',
        'NUMEXPR_NUM_THREADS',
        'SHAPEZ_WORKERS',
    ):
        raw = env.get(key)
        if raw is None:
            env[key] = cap_str
        else:
            try:
                if int(raw) > DEFAULT_CHILD_THREADS:
                    env[key] = cap_str
            except ValueError:
                env[key] = cap_str
    return env


def _close_job(job: int | None) -> None:
    if sys.platform != 'win32' or not job:
        return
    kernel32, _ = _win32_apis()
    kernel32.CloseHandle(wintypes.HANDLE(job))


def _terminate_job(job: int | None, proc: subprocess.Popen[bytes] | None) -> None:
    if sys.platform == 'win32' and job:
        kernel32, _ = _win32_apis()
        kernel32.TerminateJobObject(wintypes.HANDLE(job), 124)
    if proc is not None and proc.poll() is None:
        terminate_pid_tree(proc.pid)


def _stream_pipe(pipe: BinaryIO, log_file: TextIO, echo_stream: TextIO | None) -> None:
    try:
        while True:
            chunk = pipe.read(4096)
            if not chunk:
                break
            text = chunk.decode('utf-8', errors='replace')
            log_file.write(text)
            log_file.flush()
            if echo_stream is not None:
                echo_stream.write(text)
                echo_stream.flush()
    except OSError:
        pass


def _execute_ticket(paths: QueuePaths, ticket: dict[str, Any], mirror_stdout: bool) -> tuple[str, int, str]:
    seq = int(ticket['seq'])  # type: ignore[arg-type]
    job_id = str(ticket['job_id'])
    cmd = [str(part) for part in ticket['command']]  # type: ignore[index]
    cwd = str(ticket['cwd'])
    timeout = int(ticket['timeout_seconds'])  # type: ignore[arg-type]
    normal_priority = bool(ticket.get('normal_priority', False))
    log_path = Path(str(ticket['log_path']))
    cancel_file = paths.cancel_path(seq, job_id)

    log_path.parent.mkdir(parents=True, exist_ok=True)
    header = (
        f'[heavy-queue] START #{seq:06d} {job_id} ({ticket["name"]}) '
        f'timeout={timeout}s cwd={cwd} cmd={json.dumps(cmd, ensure_ascii=False)}\n'
    )

    creationflags = 0
    if sys.platform == 'win32':
        if not normal_priority:
            creationflags |= getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0)
        if not mirror_stdout:
            creationflags |= getattr(subprocess, 'CREATE_NO_WINDOW', 0)

    job = _create_kill_on_close_job()
    proc: subprocess.Popen[bytes] | None = None
    reader_thread: threading.Thread | None = None
    state = 'failed'
    exit_code = 1
    note = ''
    started = time.monotonic()

    try:
        with log_path.open('a', encoding='utf-8', errors='replace') as log_handle:
            log_handle.write(header)
            log_handle.flush()
            if mirror_stdout:
                sys.stderr.write(header)
                sys.stderr.flush()

            child_env = _build_child_env()
            if mirror_stdout:
                proc = subprocess.Popen(
                    cmd,
                    cwd=cwd,
                    env=child_env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    creationflags=creationflags,
                )
            else:
                proc = subprocess.Popen(
                    cmd,
                    cwd=cwd,
                    env=child_env,
                    stdin=subprocess.DEVNULL,
                    stdout=log_handle,
                    stderr=subprocess.STDOUT,
                    creationflags=creationflags,
                )

            if sys.platform == 'win32' and job is not None:
                kernel32, _ = _win32_apis()
                kernel32.AssignProcessToJobObject(wintypes.HANDLE(job), wintypes.HANDLE(int(getattr(proc, '_handle'))))

            # 把子进程 PID 写回 active.json 供 status 展示
            meta_lock = FileLock(paths.meta_lock)
            with meta_lock:
                ticket_live = _read_json(paths.ticket_path(seq, job_id))
                if ticket_live is not None:
                    ticket_live['child_pid'] = proc.pid
                    _write_json(paths.ticket_path(seq, job_id), ticket_live)
                active_live = _read_json(paths.active_file)
                if active_live is not None:
                    active_live['child_pid'] = proc.pid
                    _write_json(paths.active_file, active_live)

            if mirror_stdout and proc.stdout is not None:
                reader_thread = threading.Thread(
                    target=_stream_pipe,
                    args=(proc.stdout, log_handle, sys.stdout),
                    daemon=True,
                )
                reader_thread.start()

            deadline = started + timeout
            prev_sys_times = _read_system_times()
            overload_since: float | None = None
            while True:
                ret = proc.poll()
                if ret is not None:
                    exit_code = int(ret)
                    state = 'succeeded' if exit_code == 0 else 'failed'
                    break
                if cancel_file.exists():
                    note = '运行中被用户取消'
                    msg = f'\n[heavy-queue] CANCELLED #{seq:06d} {job_id}: {note}\n'
                    log_handle.write(msg)
                    log_handle.flush()
                    if mirror_stdout:
                        sys.stderr.write(msg)
                        sys.stderr.flush()
                    _terminate_job(job, proc)
                    state = 'cancelled'
                    exit_code = 130
                    break
                now_mono = time.monotonic()
                if now_mono >= deadline:
                    note = f'超过硬超时上限 {timeout}s，已强制终止整个进程树'
                    msg = f'\n[heavy-queue] TIMEOUT #{seq:06d} {job_id}: {note}\n'
                    log_handle.write(msg)
                    log_handle.flush()
                    if mirror_stdout:
                        sys.stderr.write(msg)
                        sys.stderr.flush()
                    _terminate_job(job, proc)
                    state = 'timed_out'
                    exit_code = 124
                    break
                cur_sys_times = _read_system_times()
                if prev_sys_times is not None and cur_sys_times is not None:
                    d_idle = cur_sys_times[0] - prev_sys_times[0]
                    d_total = cur_sys_times[1] - prev_sys_times[1]
                    if d_total > 0:
                        cpu_pct = 100.0 * (1.0 - max(0, d_idle) / d_total)
                        if cpu_pct >= MAX_SYSTEM_CPU_PERCENT:
                            if overload_since is None:
                                overload_since = now_mono
                            elif now_mono - overload_since >= CPU_OVERLOAD_GRACE_SECONDS:
                                note = (
                                    f'系统 CPU 持续 ≥{MAX_SYSTEM_CPU_PERCENT:.0f}% 超过 '
                                    f'{CPU_OVERLOAD_GRACE_SECONDS:.0f}s（当前 {cpu_pct:.1f}%），已强制终止整个进程树'
                                )
                                msg = f'\n[heavy-queue] CPU_OVERLOAD #{seq:06d} {job_id}: {note}\n'
                                log_handle.write(msg)
                                log_handle.flush()
                                if mirror_stdout:
                                    sys.stderr.write(msg)
                                    sys.stderr.flush()
                                _terminate_job(job, proc)
                                state = 'cpu_overload'
                                exit_code = 125
                                break
                        else:
                            overload_since = None
                prev_sys_times = cur_sys_times
                time.sleep(0.25)

            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                terminate_pid_tree(proc.pid)
            if reader_thread is not None:
                reader_thread.join(timeout=2)

            elapsed = time.monotonic() - started
            footer = f'[heavy-queue] END #{seq:06d} {job_id} state={state} exit={exit_code} elapsed={elapsed:.1f}s\n'
            log_handle.write(footer)
            log_handle.flush()
            if mirror_stdout:
                sys.stderr.write(footer)
                sys.stderr.flush()
    finally:
        if proc is not None and proc.poll() is None:
            _terminate_job(job, proc)
        _close_job(job)

    return state, exit_code, note


def _auto_reap_overtime_external(groups: list[dict[str, Any]], stream: TextIO) -> list[dict[str, Any]]:
    remaining: list[dict[str, Any]] = []
    for group in groups:
        age = float(group['age_seconds'])
        if age >= MAX_TIMEOUT_SECONDS:
            root_pid = int(group['root_pid'])
            pids = [int(p) for p in group['pids']]
            terminate_pid_tree(root_pid, pids)
            msg = (
                f'[heavy-queue] 已自动终止超时的未受管高负载进程树 '
                f'PID={root_pid} (运行 {_format_duration(age)} >= {MAX_TIMEOUT_SECONDS}s): {group["command"]}\n'
            )
            stream.write(msg)
            stream.flush()
        else:
            remaining.append(group)
    return remaining


def _claim_and_run_loop(
    paths: QueuePaths,
    target_job_id: str | None,
    mirror_stdout: bool,
    dispatcher_lock: FileLock | None = None,
) -> int:
    active_lock = FileLock(paths.active_lock)
    meta_lock = FileLock(paths.meta_lock)
    last_wait_note = ''

    while True:
        if not active_lock.try_acquire():
            if target_job_id is not None:
                with meta_lock:
                    hist = _find_history_record(paths, target_job_id)
                    if hist is not None:
                        return int(hist.get('exit_code', 130))  # type: ignore[arg-type]
                note = '等待当前高负载作业完成...'
                if note != last_wait_note:
                    sys.stderr.write(f'[heavy-queue] {note}\n')
                    sys.stderr.flush()
                    last_wait_note = note
            time.sleep(0.5)
            continue

        claimed: dict[str, Any] | None = None
        should_exit_code: int | None = None
        wait_note = ''
        sleep_secs = 0.3

        try:
            with meta_lock:
                _cleanup_stale_locked(paths)
                tickets = _read_tickets(paths)
                if target_job_id is None:
                    detached = [t for t in tickets if t.get('mode') == 'detached']
                    if not detached:
                        if dispatcher_lock is not None:
                            dispatcher_lock.release()
                        should_exit_code = 0
                else:
                    if not any(t.get('job_id') == target_job_id for t in tickets):
                        hist = _find_history_record(paths, target_job_id)
                        should_exit_code = int(hist.get('exit_code', 130)) if hist is not None else 1

                if should_exit_code is None and tickets:
                    head = tickets[0]
                    is_our_turn = (
                        head.get('job_id') == target_job_id
                        if target_job_id is not None
                        else head.get('mode') == 'detached'
                    )
                    if not is_our_turn:
                        wait_note = f'排队等待前序作业 #{int(head["seq"]):06d} ({head["name"]}, {head["mode"]})...'  # type: ignore[arg-type]
                    else:
                        if not bool(head.get('no_wait_external', False)):
                            ext = find_external_heavy_groups(paths)
                            ext = _auto_reap_overtime_external(ext, sys.stderr)
                            if ext:
                                oldest = ext[0]
                                wait_note = (
                                    f'等待未受管高负载进程结束 PID={oldest["root_pid"]} '
                                    f'(已运行 {_format_duration(float(oldest["age_seconds"]))} / {MAX_TIMEOUT_SECONDS}s)...'  # type: ignore[arg-type]
                                )
                                sleep_secs = 2.0
                        if not wait_note:
                            seq = int(head['seq'])  # type: ignore[arg-type]
                            job_id = str(head['job_id'])
                            head['state'] = 'running'
                            head['started_at'] = _now_iso()
                            head['runner_pid'] = os.getpid()
                            _write_json(paths.ticket_path(seq, job_id), head)
                            _write_json(paths.active_file, head)
                            claimed = head
        finally:
            if claimed is None:
                active_lock.release()

        if should_exit_code is not None:
            return should_exit_code

        if claimed is None:
            if wait_note and wait_note != last_wait_note and mirror_stdout:
                sys.stderr.write(f'[heavy-queue] {wait_note}\n')
                sys.stderr.flush()
                last_wait_note = wait_note
            time.sleep(sleep_secs)
            continue

        last_wait_note = ''
        state, exit_code, note = 'failed', 1, '执行异常中断'
        try:
            state, exit_code, note = _execute_ticket(paths, claimed, mirror_stdout=mirror_stdout)
        except KeyboardInterrupt:
            state, exit_code, note = 'cancelled', 130, '前台作业收到中断信号'
        except OSError as exc:
            state, exit_code, note = 'failed', 127, f'启动命令失败: {exc}'
            if mirror_stdout:
                sys.stderr.write(f'[heavy-queue] {note}\n')
                sys.stderr.flush()
        finally:
            with meta_lock:
                _archive_ticket(paths, claimed, state, exit_code, note)
                _unlink_quiet(paths.active_file)
            active_lock.release()

        if target_job_id is not None:
            return exit_code


def _validate_timeout(timeout: int) -> int:
    if timeout < 1 or timeout > MAX_TIMEOUT_SECONDS:
        raise SystemExit(
            f'错误：--timeout 必须在 1 到 {MAX_TIMEOUT_SECONDS} 秒（5 分钟）之间，收到 {timeout} 秒。'
            '请拆分或优化长任务后再提交。'
        )
    return timeout


def _strip_leading_dashdash(command: list[str]) -> list[str]:
    if command[:1] == ['--']:
        return command[1:]
    return command


def _create_ticket(
    paths: QueuePaths,
    *,
    mode: str,
    name: str,
    timeout: int,
    cwd: Path,
    log: Path | None,
    normal_priority: bool,
    no_wait_external: bool,
    command: list[str],
) -> dict[str, Any]:
    job_id = uuid.uuid4().hex[:10]
    seq = _next_seq(paths)
    log_path = log.resolve() if log is not None else paths.default_log_path(seq, job_id)
    ticket: dict[str, Any] = {
        'seq': seq,
        'job_id': job_id,
        'name': name or Path(command[0]).stem,
        'mode': mode,
        'state': 'queued',
        'command': command,
        'cwd': str(cwd.resolve()),
        'timeout_seconds': timeout,
        'normal_priority': normal_priority,
        'no_wait_external': no_wait_external,
        'log_path': str(log_path),
        'created_at': _now_iso(),
        'waiter_pid': os.getpid() if mode == 'foreground' else None,
        'waiter_created': get_process_creation_time(os.getpid()) if mode == 'foreground' else None,
    }
    _write_json(paths.ticket_path(seq, job_id), ticket)
    return ticket


def _ensure_dispatcher_locked(paths: QueuePaths) -> bool:
    """在持有 meta.lock 时确保后台 dispatcher 正在运行；若已有则不重复拉起。"""
    lock = FileLock(paths.dispatcher_lock)
    if not lock.try_acquire():
        return False
    lock.release()
    return True


def cmd_run(args: argparse.Namespace) -> int:
    command = _strip_leading_dashdash(args.command)
    if not command:
        raise SystemExit('错误：请在 -- 后提供要执行的命令。')
    timeout = _validate_timeout(args.timeout)
    paths = QueuePaths()
    paths.ensure()
    meta_lock = FileLock(paths.meta_lock)
    with meta_lock:
        ticket = _create_ticket(
            paths,
            mode='foreground',
            name=args.name,
            timeout=timeout,
            cwd=args.cwd,
            log=args.log,
            normal_priority=args.normal_priority,
            no_wait_external=args.no_wait_external,
            command=command,
        )
    seq = int(ticket['seq'])  # type: ignore[arg-type]
    job_id = str(ticket['job_id'])
    try:
        return _claim_and_run_loop(paths, target_job_id=job_id, mirror_stdout=True)
    except KeyboardInterrupt:
        with meta_lock:
            pending = _read_json(paths.ticket_path(seq, job_id))
            if pending is not None and pending.get('state') == 'queued':
                _archive_ticket(paths, pending, 'cancelled', 130, '前台等待期间收到中断信号')
        return 130


def cmd_enqueue(args: argparse.Namespace) -> int:
    command = _strip_leading_dashdash(args.command)
    if not command:
        raise SystemExit('错误：请在 -- 后提供要入队的命令。')
    timeout = _validate_timeout(args.timeout)
    paths = QueuePaths()
    paths.ensure()
    meta_lock = FileLock(paths.meta_lock)
    need_spawn = False
    with meta_lock:
        ticket = _create_ticket(
            paths,
            mode='detached',
            name=args.name,
            timeout=timeout,
            cwd=args.cwd,
            log=args.log,
            normal_priority=args.normal_priority,
            no_wait_external=args.no_wait_external,
            command=command,
        )
        need_spawn = _ensure_dispatcher_locked(paths)
    if need_spawn:
        _spawn_dispatcher(paths)

    if args.json:
        print(json.dumps(ticket, ensure_ascii=False))
    else:
        print(
            f'已入队 #{int(ticket["seq"]):06d} job_id={ticket["job_id"]} '
            f'name={ticket["name"]} timeout={timeout}s log={ticket["log_path"]}'
        )
    return 0


def cmd_drain(_args: argparse.Namespace) -> int:
    paths = QueuePaths()
    paths.ensure()
    dispatcher_lock = FileLock(paths.dispatcher_lock)
    if not dispatcher_lock.try_acquire():
        return 0
    try:
        return _claim_and_run_loop(paths, target_job_id=None, mirror_stdout=False, dispatcher_lock=dispatcher_lock)
    finally:
        dispatcher_lock.release()


def cmd_status(args: argparse.Namespace) -> int:
    paths = QueuePaths()
    active = _read_json(paths.active_file)
    tickets = _read_tickets(paths)
    queued = [t for t in tickets if not (active is not None and t.get('job_id') == active.get('job_id'))]
    history = _read_history(paths, limit=args.history)
    external = find_external_heavy_groups(paths)

    if args.json:
        print(
            json.dumps(
                {
                    'queue_dir': str(paths.root),
                    'active': active,
                    'queued': queued,
                    'history': history,
                    'external_heavy': external,
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 0

    print(f'队列目录: {paths.root}')
    if active:
        print(
            f'运行中: #{int(active["seq"]):06d} {active["job_id"]} ({active["name"]}) '
            f'mode={active["mode"]} timeout={active["timeout_seconds"]}s '
            f'runner={active.get("runner_pid")} child={active.get("child_pid")}'
        )
    else:
        print('运行中: 无')

    print(f'排队中 ({len(queued)}):')
    for item in queued:
        print(
            f'  - #{int(item["seq"]):06d} {item["job_id"]} ({item["name"]}) '
            f'mode={item["mode"]} timeout={item["timeout_seconds"]}s'
        )

    print(f'外部高负载进程 ({len(external)}):')
    for group in external:
        age = float(group['age_seconds'])  # type: ignore[arg-type]
        flag = ' [OVERTIME >= 300s]' if age >= MAX_TIMEOUT_SECONDS else ''
        print(f'  - PID={group["root_pid"]} tree={group["pids"]} age={_format_duration(age)}{flag}: {group["command"]}')

    print(f'最近历史 ({len(history)}):')
    for rec in reversed(history):
        print(
            f'  - #{int(rec["seq"]):06d} {rec["job_id"]} ({rec["name"]}) '
            f'state={rec.get("state")} exit={rec.get("exit_code")} finished={rec.get("finished_at")}'
        )
    return 0


def cmd_wait(args: argparse.Namespace) -> int:
    paths = QueuePaths()
    paths.ensure()
    job_id = args.job_id

    while True:
        hist = _find_history_record(paths, job_id)
        if hist is not None:
            log_path = Path(str(hist.get('log_path', '')))
            if args.tail > 0 and log_path.is_file():
                lines = log_path.read_text(encoding='utf-8', errors='replace').splitlines()
                for line in lines[-args.tail :]:
                    print(line)
            print(f'[heavy-queue] {job_id} finished: state={hist.get("state")} exit={hist.get("exit_code")}')
            return int(hist.get('exit_code', 1))  # type: ignore[arg-type]

        tickets = _read_tickets(paths)
        match = next((t for t in tickets if t.get('job_id') == job_id), None)
        if match is None:
            raise SystemExit(f'错误：未在队列或历史记录中找到 job_id={job_id}。')

        if match.get('mode') == 'detached':
            meta_lock = FileLock(paths.meta_lock)
            need_spawn = False
            with meta_lock:
                if any(t.get('job_id') == job_id for t in _read_tickets(paths)):
                    need_spawn = _ensure_dispatcher_locked(paths)
            if need_spawn:
                _spawn_dispatcher(paths)

        time.sleep(args.poll)


def cmd_cancel(args: argparse.Namespace) -> int:
    paths = QueuePaths()
    paths.ensure()
    job_id = args.job_id
    meta_lock = FileLock(paths.meta_lock)

    with meta_lock:
        tickets = _read_tickets(paths)
        match = next((t for t in tickets if t.get('job_id') == job_id), None)
        if match is None:
            hist = _find_history_record(paths, job_id)
            if hist is not None:
                print(f'作业 {job_id} 已结束：state={hist.get("state")} exit={hist.get("exit_code")}')
                return 0
            raise SystemExit(f'错误：未找到 job_id={job_id}。')

        seq = int(match['seq'])  # type: ignore[arg-type]
        if match.get('state') == 'queued':
            _archive_ticket(paths, match, 'cancelled', 130, '通过 cancel 命令在排队阶段取消')
            print(f'已取消排队作业 #{seq:06d} {job_id}')
            return 0

        if not args.kill:
            raise SystemExit(f'错误：作业 #{seq:06d} {job_id} 正在运行中；如需中止请追加 --kill。')
        paths.cancel_path(seq, job_id).write_text(_now_iso() + '\n', encoding='utf-8')
        print(f'已向运行中作业 #{seq:06d} {job_id} 发送停止信号')
        return 0


def cmd_reap(args: argparse.Namespace) -> int:
    paths = QueuePaths()
    groups = find_external_heavy_groups(paths)
    overtime = [g for g in groups if float(g['age_seconds']) >= MAX_TIMEOUT_SECONDS]  # type: ignore[arg-type]
    if not overtime:
        print(f'未发现超过 {MAX_TIMEOUT_SECONDS}s（5 分钟）的未受管高负载进程。')
        return 0

    for group in overtime:
        age = float(group['age_seconds'])  # type: ignore[arg-type]
        root_pid = int(group['root_pid'])  # type: ignore[arg-type]
        pids = [int(p) for p in group['pids']]  # type: ignore[index]
        if args.dry_run:
            print(
                f'[DRY-RUN] 将终止超时进程树 root={root_pid} pids={pids} age={_format_duration(age)}: {group["command"]}'
            )
        else:
            killed = terminate_pid_tree(root_pid, pids)
            print(f'已终止超时进程树 root={root_pid} pids={killed} age={_format_duration(age)}: {group["command"]}')
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description='本机高负载作业 FIFO 排队与 5 分钟硬超时调度器')
    sub = parser.add_subparsers(dest='subcommand', required=True)

    def add_job_flags(target: argparse.ArgumentParser) -> None:
        target.add_argument('--name', default='', help='作业名称标记')
        target.add_argument(
            '--timeout',
            type=int,
            default=DEFAULT_TIMEOUT_SECONDS,
            help=f'硬超时秒数，默认且上限均为 {MAX_TIMEOUT_SECONDS} 秒（5 分钟）',
        )
        target.add_argument('--cwd', type=Path, default=REPO_ROOT, help='工作目录，默认仓库根目录')
        target.add_argument('--log', type=Path, help='自定义日志输出路径')
        target.add_argument('--normal-priority', action='store_true', help='保持普通优先级（默认 Below Normal）')
        target.add_argument('--no-wait-external', action='store_true', help='跳过队列外本仓库进程等待检查')
        target.add_argument('command', nargs=argparse.REMAINDER, help='要执行的完整命令（前置 --）')

    p_run = sub.add_parser('run', help='加入 FIFO 队列并阻塞等待当前作业执行完成')
    add_job_flags(p_run)
    p_run.set_defaults(func=cmd_run)

    p_enq = sub.add_parser('enqueue', help='加入 FIFO 队列，前序完成后由后台调度器自动顺序执行')
    add_job_flags(p_enq)
    p_enq.add_argument('--json', action='store_true', help='以 JSON 输出入队票据')
    p_enq.set_defaults(func=cmd_enqueue)

    p_status = sub.add_parser('status', help='查看当前运行中作业、排队队列、外部重进程与历史')
    p_status.add_argument('--json', action='store_true', help='以 JSON 格式输出状态')
    p_status.add_argument('--history', type=int, default=10, help='展示最近历史记录条数，默认 10')
    p_status.set_defaults(func=cmd_status)

    p_wait = sub.add_parser('wait', help='等待指定 job_id 完成并返回其退出码')
    p_wait.add_argument('job_id', help='enqueue 返回的 job_id')
    p_wait.add_argument('--poll', type=float, default=0.5, help='轮询间隔秒数，默认 0.5')
    p_wait.add_argument('--tail', type=int, default=30, help='完成后输出日志末尾行数，默认 30')
    p_wait.set_defaults(func=cmd_wait)

    p_cancel = sub.add_parser('cancel', help='取消排队中的作业，或配合 --kill 终止运行中作业')
    p_cancel.add_argument('job_id', help='目标 job_id')
    p_cancel.add_argument('--kill', action='store_true', help='允许终止正在运行的作业进程树')
    p_cancel.set_defaults(func=cmd_cancel)

    p_reap = sub.add_parser('reap', help='清理运行超过 5 分钟（300s）的未受管本仓库高负载进程树')
    p_reap.add_argument('--dry-run', action='store_true', help='仅预览待终止进程树，不执行终止')
    p_reap.set_defaults(func=cmd_reap)

    p_drain = sub.add_parser('_drain', help=argparse.SUPPRESS)
    p_drain.set_defaults(func=cmd_drain)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == '__main__':
    raise SystemExit(main())
