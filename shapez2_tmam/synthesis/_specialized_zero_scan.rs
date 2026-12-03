//! 四象限五层以内的“零针前缀”专项普查（独立标准库实现，便于与合成器证书交叉核对）。
//!
//! 用法：`_specialized_zero_scan <HEIGHT> <START> <END>` 或 `check <HEIGHT>`。
//! `START..END` 按最小列的秩划分，END 为 0 时包含剩余列。
//! 每类按最小旋转代表计一次。两列布尔矩阵只用于普查加速。
//! 残余表示零尾针未命中，包含可制作与不可制作的目标。

use std::env;
use std::io::{self, BufRead};
use std::process;

#[path = "../circuits/compiler_backend/_native_parallel.rs"]
mod native_parallel;

const EMPTY: u8 = 0;
const NORMAL: u8 = 1;
const PIN: u8 = 2;
const CRYSTAL: u8 = 3;
const SYMBOLS: [char; 4] = ['E', 'N', 'P', 'C'];
const MAX_HEIGHT: usize = 5;

#[inline]
fn cell(column: u32, z: usize) -> u8 {
    ((column >> (2 * z)) & 3) as u8
}

#[inline]
fn place(column: u32, z: usize, value: u8) -> u32 {
    column | ((value as u32) << (2 * z))
}

/// `column_rules._check_column_flags` 的逐格展开；不足五层的上格按空处理。
fn admissible(column: u32, height: usize) -> bool {
    let read = |z: usize| if z < height { cell(column, z) } else { EMPTY };
    let z0 = read(0);
    let z1 = read(1);
    let z2 = read(2);
    let z3 = read(3);
    let z4 = read(4);
    let unsupported_pin = (z0 == EMPTY && z1 == PIN)
        || (z1 == EMPTY && z2 == PIN)
        || (z2 == EMPTY && z3 == PIN)
        || (z3 == EMPTY && z4 == PIN);
    let pin_outside_prefix = (z1 == PIN && z0 != PIN && [z2, z3, z4].contains(&CRYSTAL))
        || (z2 == PIN && !(z0 == PIN && z1 == PIN) && (z3 == CRYSTAL || z4 == CRYSTAL))
        || (z3 == PIN && !(z0 == PIN && z1 == PIN && z2 == PIN) && z4 == CRYSTAL);
    let nearest1 = z1 == NORMAL || (z1 == EMPTY && z0 == NORMAL);
    let nearest2 = z2 == NORMAL || (z2 == EMPTY && nearest1);
    let unsupported_crystal = (z1 == CRYSTAL && z0 == EMPTY)
        || (z2 == CRYSTAL && z1 == EMPTY && z0 != NORMAL)
        || (z3 == CRYSTAL && z2 == EMPTY && !nearest1)
        || (z4 == CRYSTAL && z3 == EMPTY && !nearest2);
    let gap = (z1 == EMPTY && z0 == CRYSTAL && (z2 == CRYSTAL || z3 == CRYSTAL || z4 == CRYSTAL))
        || (z2 == EMPTY && (z0 == CRYSTAL || z1 == CRYSTAL) && (z3 == CRYSTAL || z4 == CRYSTAL))
        || (z3 == EMPTY && (z0 == CRYSTAL || z1 == CRYSTAL || z2 == CRYSTAL) && z4 == CRYSTAL);
    let supported_gap = z0 == CRYSTAL
        && z4 == CRYSTAL
        && z1 == NORMAL
        && ((z2 == EMPTY && z3 == NORMAL) || (z2 == NORMAL && z3 == EMPTY));
    !(unsupported_pin || pin_outside_prefix || unsupported_crystal || (gap && !supported_gap))
}

/// `half_support.half_support_row`：返回 1 已支撑、0 待支撑、-1 失败。
fn half_support_row(
    lower0: u8,
    lower1: u8,
    upper0: u8,
    upper1: u8,
    supported_below: bool,
    ground: bool,
    continues: bool,
    side_support: bool,
) -> i8 {
    if !ground && ((upper0 == PIN && lower0 == EMPTY) || (upper1 == PIN && lower1 == EMPTY)) {
        return -1;
    }
    let linked =
        (lower0 == CRYSTAL && upper0 == CRYSTAL) || (lower1 == CRYSTAL && upper1 == CRYSTAL);
    let attached0 = upper0 == NORMAL || upper0 == CRYSTAL;
    let attached1 = upper1 == NORMAL || upper1 == CRYSTAL;
    let witness0 = attached0 && (lower0 == PIN || (!linked && lower0 != EMPTY));
    let witness1 = attached1 && (lower1 == PIN || (!linked && lower1 != EMPTY));
    let supported = ground || side_support || (linked && supported_below) || witness0 || witness1;
    if supported {
        return 1;
    }
    if (attached0 || attached1) && !continues {
        return -1;
    }
    0
}

/// `CornerBuilder.stable_half` 的两列原始半形（外侧不借N柱）。
fn stable_half(left: u32, right: u32, height: usize) -> bool {
    let mut lower = (EMPTY, EMPTY);
    let mut supported = false;
    for z in 0..height {
        let upper = (cell(left, z), cell(right, z));
        let continues = z + 1 < height
            && ((upper.0 == CRYSTAL && cell(left, z + 1) == CRYSTAL)
                || (upper.1 == CRYSTAL && cell(right, z + 1) == CRYSTAL));
        let status = half_support_row(
            lower.0,
            lower.1,
            upper.0,
            upper.1,
            supported,
            z == 0,
            continues,
            false,
        );
        if status < 0 {
            return false;
        }
        supported = status == 1;
        lower = upper;
    }
    true
}

/// 与原版 K 判据同向：同层非针互达，向上通行，只有晶晶接触允许向下。
fn in_support_class(columns: &[u32; 4], height: usize) -> bool {
    let mask = (1u32 << height) - 1;
    let mut occupied = 0;
    let mut pins = 0;
    let mut crystals = 0;
    let mut ground = 0;
    for (q, &column) in columns.iter().enumerate() {
        let pack = |word: u32| {
            let v = word & 0x5555;
            let v = (v | (v >> 1)) & 0x3333;
            let v = (v | (v >> 2)) & 0x0f0f;
            ((v | (v >> 4)) & mask) << (q * height)
        };
        let low = pack(column);
        let high = pack(column >> 1);
        occupied |= low | high;
        pins |= high & !low;
        crystals |= low & high;
        ground |= 1 << (q * height);
    }
    let mut reached = (occupied & ground) | pins;
    let solid = occupied & !pins;
    let all = (1 << (4 * height)) - 1;
    loop {
        let across = reached & solid;
        let right = ((across << height) & all) | (across >> (3 * height));
        let left = (across >> height) | ((across << (3 * height)) & all);
        let new = reached
            | ((right | left) & solid)
            | ((reached << 1) & occupied & !ground)
            | (((reached & crystals & !ground) >> 1) & crystals);
        if new == occupied {
            return true;
        }
        if new == reached {
            return false;
        }
        reached = new;
    }
}

/// 下料已在 K 中，新增单层的块落点等于其占用列中现有最高挡再加一。
fn replay_hybrid(prefix: &[u32; 4], target: &[u32; 4], height: usize) -> bool {
    let mut tops: [usize; 4] = std::array::from_fn(|q| {
        (0..height)
            .rev()
            .find(|&z| cell(prefix[q], z) != EMPTY)
            .map_or(0, |z| z + 1)
    });
    for z in 0..height {
        let mut ordinary = 0u8;
        let mut anchored = 0u8;
        for q in 0..4 {
            let old = cell(prefix[q], z);
            let want = cell(target[q], z);
            if old == want {
                continue;
            }
            if old != EMPTY || tops[q] > z {
                return false;
            }
            if want == PIN {
                if tops[q] != z {
                    return false;
                }
                tops[q] = z + 1;
            } else if want == NORMAL {
                ordinary |= 1 << q;
                if tops[q] == z {
                    anchored |= 1 << q;
                }
            } else {
                return false;
            }
        }
        for _ in 0..3 {
            let neighbors = (anchored << 1) | (anchored >> 1) | (anchored << 3) | (anchored >> 3);
            anchored |= neighbors & ordinary;
        }
        if anchored != ordinary {
            return false;
        }
        for q in 0..4 {
            if ordinary & (1 << q) != 0 {
                tops[q] = z + 1;
            }
        }
    }
    true
}

/// `row_support.addition_needs_lower`：本层新增格是否缺少直接下挡。
fn addition_needs_lower(material: u8, left: u8, right: u8, opposite: u8) -> bool {
    let near_anchor = left == PIN || right == PIN;
    let far_anchor = opposite == PIN;
    let bridge = left == NORMAL || right == NORMAL;
    let pin = material == CRYSTAL;
    let ordinary = material == NORMAL;
    pin || (ordinary && !near_anchor && !(far_anchor && bridge))
}

fn advance_stack_height(
    height: usize,
    row_height: usize,
    material: u8,
    left: u8,
    right: u8,
    opposite: u8,
) -> usize {
    if addition_needs_lower(material, left, right, opposite) {
        row_height
    } else {
        height
    }
}

fn plain_anchor_height(
    height: usize,
    partner_height: usize,
    row_height: usize,
    material: u8,
    partner: u8,
) -> usize {
    if height < row_height && material == 2 && partner == 1 && partner_height >= row_height {
        row_height
    } else {
        height
    }
}

fn plain_support_missing(height: usize, row_height: usize, material: u8, partner: u8) -> bool {
    height >= row_height && material == 1 && partner != 2 && partner != 5
}

/// `prefix_closure._crystal_witnesses`：每个含晶区间内最低的两列支撑见证。
fn crystal_witnesses(left: &[u8], right: &[u8]) -> [(i32, i32); MAX_HEIGHT] {
    let mut found = [(0, 0); MAX_HEIGHT];
    let mut count = 0;
    let mut witness = [6i32, 6i32];
    let mut linked = false;
    let mut has_crystal = false;
    for z in 0..left.len() {
        let (a, b) = (left[z], right[z]);
        has_crystal |= a == CRYSTAL || b == CRYSTAL;
        for (index, (material, column)) in [(a, left), (b, right)].iter().enumerate() {
            if *material == EMPTY || *material == PIN {
                continue;
            }
            let lower = if z == 0 { EMPTY } else { column[z - 1] };
            if z == 0 || lower == PIN || (!linked && lower != EMPTY) {
                witness[index] = witness[index].min(z as i32 + 1);
            }
        }
        linked = z + 1 < left.len()
            && ((a == CRYSTAL && left[z + 1] == CRYSTAL)
                || (b == CRYSTAL && right[z + 1] == CRYSTAL));
        if !linked {
            if has_crystal {
                found[count] = (witness[0], witness[1]);
                count += 1;
            }
            witness = [6, 6];
            has_crystal = false;
        }
    }
    found
}

/// `prefix_closure.minimal_start` 的四象限、五层以内、切向 0/1 分支。
fn minimal_start(columns: &[u32; 4], height: usize, start: usize) -> Option<[u32; 4]> {
    let layers = height;
    let mut heights = [0usize; 4];
    for q in 0..4 {
        heights[q] = (0..height)
            .filter(|&z| cell(columns[q], z) == CRYSTAL)
            .map(|z| z + 1)
            .max()
            .unwrap_or(0);
    }
    if heights.iter().all(|&height| height == 0) {
        let mut prefix = [0u32; 4];
        for q in 0..4 {
            let material = cell(columns[q], 0);
            if material != EMPTY {
                prefix[q] = place(0, 0, material);
            }
        }
        return Some(prefix);
    }
    let pairs = [
        ((start) % 4, (start + 1) % 4),
        ((start + 2) % 4, (start + 3) % 4),
    ];
    for &(q, r) in pairs.iter() {
        let left: [u8; MAX_HEIGHT] = std::array::from_fn(|z| cell(columns[q], z));
        let right: [u8; MAX_HEIGHT] = std::array::from_fn(|z| cell(columns[r], z));
        for (witness_q, witness_r) in crystal_witnesses(&left[..layers], &right[..layers]) {
            if heights[q] as i32 >= witness_q || heights[r] as i32 >= witness_r {
                continue;
            }
            if witness_q == 6 && witness_r == 6 {
                return None;
            }
            if witness_q <= 5 {
                heights[q] = heights[q].max(witness_q as usize);
            }
            if witness_r <= 5 {
                heights[r] = heights[r].max(witness_r as usize);
            }
        }
    }
    for z in (0..layers).rev() {
        let mut row = [0u8; 4];
        for q in 0..4 {
            let material = cell(columns[q], z);
            if material == EMPTY || material == CRYSTAL {
                continue;
            }
            let supported = z == 0 || cell(columns[q], z - 1) != EMPTY;
            row[q] = (if material == PIN { 3 } else { 1 }) + supported as u8;
        }
        let plain_pairs = || {
            pairs
                .into_iter()
                .filter(|&(q, r)| cell(columns[q], z) != CRYSTAL && cell(columns[r], z) != CRYSTAL)
        };
        for (q, r) in plain_pairs() {
            for (own, neighbor) in [(q, r), (r, q)] {
                heights[own] = plain_anchor_height(
                    heights[own],
                    heights[neighbor],
                    z + 1,
                    row[own],
                    row[neighbor],
                );
            }
        }
        let delta: [u8; 4] = std::array::from_fn(|q| if heights[q] <= z { row[q] } else { 0 });
        heights = std::array::from_fn(|q| {
            advance_stack_height(
                heights[q],
                z + 1,
                delta[q],
                delta[(q + 3) % 4],
                delta[(q + 1) % 4],
                delta[(q + 2) % 4],
            )
        });
        for (q, r) in plain_pairs() {
            if plain_support_missing(heights[q], z + 1, row[q], row[r])
                || plain_support_missing(heights[r], z + 1, row[r], row[q])
            {
                return None;
            }
        }
    }
    let mut prefix = [0u32; 4];
    for q in 0..4 {
        for z in 0..heights[q].min(height) {
            let material = cell(columns[q], z);
            if material != EMPTY {
                prefix[q] = place(prefix[q], z, material);
            }
        }
    }
    Some(prefix)
}

#[inline]
fn rotate(tuple: &[u32; 4], shift: usize) -> [u32; 4] {
    [
        tuple[shift % 4],
        tuple[(shift + 1) % 4],
        tuple[(shift + 2) % 4],
        tuple[(shift + 3) % 4],
    ]
}

/// C4 旋转等价类的唯一代表：该定向元组不大于自身任一非零旋转。
fn canonical(tuple: &[u32; 4]) -> bool {
    [1usize, 2, 3]
        .iter()
        .all(|&shift| *tuple <= rotate(tuple, shift))
}

fn orbit_size(tuple: &[u32; 4]) -> u64 {
    let mut size = 0;
    for shift in 0..4 {
        let turned = rotate(tuple, shift);
        if (0..shift).all(|earlier| rotate(tuple, earlier) != turned) {
            size += 1;
        }
    }
    size
}

fn sample(tuple: &[u32; 4], height: usize) -> String {
    let mut text = String::new();
    for q in 0..4 {
        if q > 0 {
            text.push('|');
        }
        for z in 0..height {
            text.push(SYMBOLS[cell(tuple[q], z) as usize]);
        }
    }
    text
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Rejected,
    I0,
    I1,
    BadPrefix,
    Residual,
}

fn classify(
    tuple: &[u32; 4],
    height: usize,
    columns: usize,
    stable: &[bool],
    rank_of: &[u16],
) -> Kind {
    let rank = |q: usize| rank_of[tuple[q] as usize] as usize;
    for start in 0..2 {
        let (a, b, c, d) = (start, start + 1, (start + 2) % 4, (start + 3) % 4);
        if stable[rank(a) * columns + rank(b)] && stable[rank(c) * columns + rank(d)] {
            return Kind::I0;
        }
    }
    if !in_support_class(tuple, height) {
        return Kind::Rejected;
    }
    for start in 0..2 {
        if let Some(prefix) = minimal_start(tuple, height, start) {
            let paired = (0..2).all(|side| {
                let q = (start + side * 2) % 4;
                let r = (q + 1) % 4;
                admissible(prefix[q], height)
                    && admissible(prefix[r], height)
                    && stable_half(prefix[q], prefix[r], height)
            });
            return if paired && replay_hybrid(&prefix, tuple, height) {
                Kind::I1
            } else {
                Kind::BadPrefix
            };
        }
    }
    Kind::Residual
}

#[derive(Default)]
struct Counters {
    orbits: u64,
    weighted: u64,
    i0: u64,
    i1: u64,
    rejected_k: u64,
    residual: u64,
    bad_prefix: u64,
    samples: Vec<String>,
}

impl Counters {
    fn merge(&mut self, other: Counters) {
        self.orbits += other.orbits;
        self.weighted += other.weighted;
        self.i0 += other.i0;
        self.i1 += other.i1;
        self.rejected_k += other.rejected_k;
        self.residual += other.residual;
        self.bad_prefix += other.bad_prefix;
        for name in other.samples {
            if self.samples.len() < 4 && !self.samples.contains(&name) {
                self.samples.push(name);
            }
        }
    }
}

fn count_range(
    first: usize,
    last: usize,
    columns: &[u32],
    stable: &[bool],
    rank_of: &[u16],
    height: usize,
) -> Counters {
    let total = columns.len();
    let mut out = Counters::default();
    for k in first..last {
        let least = columns[k];
        for &c1 in &columns[k..] {
            for &c2 in &columns[k..] {
                for &c3 in &columns[k..] {
                    let tuple = [least, c1, c2, c3];
                    if tuple == [0; 4] || !canonical(&tuple) {
                        continue;
                    }
                    out.orbits += 1;
                    out.weighted += orbit_size(&tuple);
                    match classify(&tuple, height, total, stable, rank_of) {
                        Kind::Rejected => out.rejected_k += 1,
                        Kind::I0 => out.i0 += 1,
                        Kind::I1 => out.i1 += 1,
                        Kind::BadPrefix => out.bad_prefix += 1,
                        Kind::Residual => {
                            out.residual += 1;
                            if out.samples.len() < 4 {
                                let text = sample(&tuple, height);
                                if !out.samples.contains(&text) {
                                    out.samples.push(text);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

fn usage() -> ! {
    eprintln!(
        "用法：_specialized_zero_scan <HEIGHT 2..5> <START> <END> | check <HEIGHT> | count-i0 <HEIGHT>"
    );
    process::exit(2)
}

/// Burnside：两个候选切向的交集是半形邻接图上的四步闭路。
fn count_i0(stable: &[bool], n: usize) -> (u64, u64) {
    let edges = stable.iter().filter(|&&b| b).count() as u64;
    let diagonal = (0..n).filter(|&i| stable[i * n + i]).count() as u64;
    let mut walks = 0u64;
    for a in 0..n {
        for b in 0..n {
            let common = stable[a * n..(a + 1) * n]
                .iter()
                .zip(&stable[b * n..(b + 1) * n])
                .filter(|&(&x, &y)| x && y)
                .count() as u64;
            walks += common * common;
        }
    }
    let oriented = 2 * edges * edges - walks;
    ((oriented + edges + 2 * diagonal) / 4 - 1, oriented - 1)
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(first) = args.first() else { usage() };
    let stdin = first == "check";
    let formula = first == "count-i0";
    let height: usize = args
        .get(usize::from(stdin || formula))
        .and_then(|s| s.parse().ok())
        .filter(|h| (2..=MAX_HEIGHT).contains(h))
        .unwrap_or_else(|| usage());

    let mut columns: Vec<u32> = (0u32..(1u32 << (2 * height)))
        .filter(|&value| admissible(value, height))
        .collect();
    columns.sort_unstable();
    let total = columns.len();
    // 两列稳定性查表只作为普查加速器，与合成器判据同源但不当成游戏 ROM。
    let mut stable = vec![false; total * total];
    for a in 0..total {
        for b in 0..total {
            stable[a * total + b] = stable_half(columns[a], columns[b], height);
        }
    }
    let mut rank_of = vec![u16::MAX; 1 << (2 * height)];
    for (rank, &value) in columns.iter().enumerate() {
        rank_of[value as usize] = rank as u16;
    }

    if formula {
        let (orbits, oriented) = count_i0(&stable, total);
        println!(
            "{{\"height\":{height},\"column_count\":{total},\"i0\":{orbits},\"i0_oriented\":{oriented}}}"
        );
        return;
    }
    if stdin {
        for line in io::stdin().lock().lines() {
            let line = line.expect("读取差分输入失败");
            let values: Vec<u32> = line
                .split_whitespace()
                .map(|value| value.parse().unwrap_or_else(|_| usage()))
                .collect();
            let tuple: [u32; 4] = values.try_into().unwrap_or_else(|_| usage());
            let result = if tuple == [0; 4]
                || tuple.iter().any(|&code| {
                    rank_of
                        .get(code as usize)
                        .is_none_or(|&rank| rank == u16::MAX)
                }) {
                "rejected"
            } else {
                match classify(&tuple, height, total, &stable, &rank_of) {
                    Kind::Rejected => "rejected",
                    Kind::I0 => "I0",
                    Kind::I1 => "I1",
                    Kind::BadPrefix => "bad_prefix",
                    Kind::Residual => "residual",
                }
            };
            println!("{result}");
        }
        return;
    }
    let parse = |i: usize| {
        args.get(i)
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or_else(|| usage())
    };
    let start = parse(1);
    let end = match parse(2) {
        0 => total,
        value => value,
    };
    if start >= end || end > total {
        usage();
    }
    let ranks: Vec<usize> = (start..end).collect();
    let parts = native_parallel::ordered_chunks(&ranks, |chunk| {
        count_range(
            chunk[0],
            chunk[chunk.len() - 1] + 1,
            &columns,
            &stable,
            &rank_of,
            height,
        )
    });
    let workers = parts.len();
    let mut merged = Counters::default();
    for part in parts {
        merged.merge(part);
    }
    let samples = merged
        .samples
        .iter()
        .map(|text| format!("\"{}\"", text))
        .collect::<Vec<_>>()
        .join(",");
    println!(
        concat!(
            "{{\"line\":\"total\",\"height\":{},\"start\":{},\"end\":{},\"column_count\":{},",
            "\"workers\":{},\"orbits\":{},\"weighted_oriented\":{},\"i0\":{},\"i1\":{},",
            "\"rejected_k\":{},\"residual\":{},\"bad_prefix\":{},\"samples\":[{}]}}"
        ),
        height,
        start,
        end,
        total,
        workers,
        merged.orbits,
        merged.weighted,
        merged.i0,
        merged.i1,
        merged.rejected_k,
        merged.residual,
        merged.bad_prefix,
        samples
    );
}
