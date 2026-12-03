//! `Rules(4, 5).pin` 的独立前向实现（不依赖零扫描，也不引入其它模块）。
//!
//! 列编码与 `_specialized_zero_scan` 一致：每列自底向上每层占 2 位，
//! `0` 空、`1` 普通块 N、`2` 针 P、`3` 晶体 C；五层共占低 10 位，高位忽略。
//! 这里的 C 只对应 `physics` 中首字母为小写 `c` 的晶体格（`Rules.crystal` 产出的
//! `c` + 颜色）；大写部件如 `Cu`、`Cr`、`Su` 全部算普通块 N。`Rules.groups` 的晶体
//! 上下互达与 `fused=True` 的融合组都只认小写 `c`，所以融合组只由晶体组成，普通块
//! 与针永远不会进入被整组删除的融合组。
//!
//! `pin` 逐字对应合成器物理：
//!
//! 1. 以删前底层的非空格为掩码补针（`(0, q) = PIN`）；
//! 2. 晶体融合组（仅晶体参与，普通块与针都不是融合组成员）只要含顶层 `z = 4`
//!    的格子，整组删除；
//! 3. 其余 `z < 4` 的格子整体上移一层；
//! 4. 按 `Rules.collapse` 结算一次重力：先求静止组，再让非晶体的活动块按落点公式
//!    落到“本列已通过屏障的最高格 + 1”，最后按高度上限截断。
//!
//! 静止语义（`Rules.stationary`）：同层相邻的非针格互达，晶体额外允许上下相邻的
//! 晶格互达；针永远是自己一个单例组，既不并入别的组，也不用自身邻接扩展。
//! 某组有底层格即落地；否则当它的“下方组”被全部移除时一起被移除。落地的针因此
//! 能托住其上方的组。
//!
//! 活动块语义：没有晶体时 `collapse` 不做静止判定，所有格都活动；有晶体时活动格
//! 只包含非晶体格，非静止的晶体直接消失（晶体不会下落）。

const EMPTY: u8 = 0;
const NORMAL: u8 = 1;
const PIN: u8 = 2;
const CRYSTAL: u8 = 3;

/// 高度上限；层号 `z` 取 `0..MAX_HEIGHT`。
const MAX_HEIGHT: usize = 5;
/// 四象限五层的格位总数，格位索引为 `z * 4 + q`。
const CELLS: usize = 4 * MAX_HEIGHT;
/// 顶层格位位掩码（`z = MAX_HEIGHT - 1`）。
const TOP_ROW: u32 = 0xF << (4 * (MAX_HEIGHT - 1));
/// 底层格位位掩码。
const GROUND_ROW: u32 = 0xF;

#[inline]
fn cell(column: u32, z: usize) -> u8 {
    ((column >> (2 * z)) & 3) as u8
}

#[inline]
fn place(column: u32, z: usize, value: u8) -> u32 {
    column | ((value as u32) << (2 * z))
}

#[inline]
fn bit(index: usize) -> u32 {
    1 << index
}

/// 按同层非针互达、晶体上下互达的规则做连通分量划分；分量按其最小格位升序返回。
fn components(board: Board) -> Vec<u32> {
    let mut remaining = board.occupied;
    let mut groups = Vec::new();
    for start in 0..CELLS {
        let start_bit = bit(start);
        if remaining & start_bit == 0 {
            continue;
        }
        remaining &= !start_bit;
        let mut group = start_bit;
        let mut queue = vec![start];
        while let Some(index) = queue.pop() {
            if board.pins & bit(index) != 0 {
                continue;
            }
            let z = index / 4;
            let q = index % 4;
            let mut neighbors = [CELLS; 4];
            let mut count = 0;
            neighbors[count] = z * 4 + (q + 3) % 4;
            count += 1;
            neighbors[count] = z * 4 + (q + 1) % 4;
            count += 1;
            if board.crystals & bit(index) != 0 {
                if z > 0 && board.crystals & bit(index - 4) != 0 {
                    neighbors[count] = index - 4;
                    count += 1;
                }
                if z + 1 < MAX_HEIGHT && board.crystals & bit(index + 4) != 0 {
                    neighbors[count] = index + 4;
                    count += 1;
                }
            }
            for &neighbor in &neighbors[..count] {
                let neighbor_bit = bit(neighbor);
                if remaining & neighbor_bit != 0 && board.pins & neighbor_bit == 0 {
                    remaining &= !neighbor_bit;
                    group |= neighbor_bit;
                    queue.push(neighbor);
                }
            }
        }
        groups.push(group);
    }
    groups
}

/// 四象限五层的非空格位及类别位集。
#[derive(Clone, Copy, Default)]
struct Board {
    occupied: u32,
    pins: u32,
    crystals: u32,
}

impl Board {
    fn from_columns(columns: &[u32; 4]) -> Self {
        let mut board = Self::default();
        for (q, &column) in columns.iter().enumerate() {
            for z in 0..MAX_HEIGHT {
                let value = cell(column, z);
                if value != EMPTY {
                    board.insert(z * 4 + q, value);
                }
            }
        }
        board
    }

    fn to_columns(self) -> [u32; 4] {
        let mut columns = [0u32; 4];
        for index in 0..CELLS {
            if self.occupied & bit(index) == 0 {
                continue;
            }
            let z = index / 4;
            let q = index % 4;
            columns[q] = place(columns[q], z, self.kind(index));
        }
        columns
    }

    fn kind(self, index: usize) -> u8 {
        if self.crystals & bit(index) != 0 {
            CRYSTAL
        } else if self.pins & bit(index) != 0 {
            PIN
        } else if self.occupied & bit(index) != 0 {
            NORMAL
        } else {
            EMPTY
        }
    }

    /// 写入一个格位（同一位集互斥，先清空再置位）。
    fn insert(&mut self, index: usize, kind: u8) {
        let mask = !bit(index);
        self.occupied &= mask;
        self.pins &= mask;
        self.crystals &= mask;
        if kind == EMPTY {
            return;
        }
        self.occupied |= bit(index);
        if kind == PIN {
            self.pins |= bit(index);
        } else if kind == CRYSTAL {
            self.crystals |= bit(index);
        }
    }

    /// 只保留指定类别的格位（用于晶体融合组）。
    fn only_crystals(self) -> Self {
        Self {
            occupied: self.crystals,
            pins: 0,
            crystals: self.crystals,
        }
    }
}

/// 最大静止格位集；`Rules.stationary` 的位集版本。
fn stationary(board: Board) -> u32 {
    let groups = components(board);
    if groups.is_empty() {
        return 0;
    }
    let mut owner = [u8::MAX; CELLS];
    for (index, &group) in groups.iter().enumerate() {
        for position in 0..CELLS {
            if group & bit(position) != 0 {
                owner[position] = index as u8;
            }
        }
    }
    let count = groups.len();
    let mut ground = vec![false; count];
    for position in 0..CELLS {
        if board.occupied & bit(position) != 0 && position / 4 == 0 {
            ground[owner[position] as usize] = true;
        }
    }
    // supports[g] 是 g 的下方组集合；同一对组之间的多条垂直接触只算一次支撑。
    let mut supports = vec![0u32; count];
    for position in 0..CELLS {
        if board.occupied & bit(position) == 0 || position / 4 == 0 {
            continue;
        }
        let below = position - 4;
        if board.occupied & bit(below) == 0 {
            continue;
        }
        let above_group = owner[position] as usize;
        let below_group = owner[below] as usize;
        if above_group != below_group {
            supports[above_group] |= bit(below_group);
        }
    }
    let mut counts: Vec<i32> = supports
        .iter()
        .map(|edges| edges.count_ones() as i32)
        .collect();
    let mut removed = vec![false; count];
    let mut queue: Vec<usize> = (0..count)
        .filter(|&index| counts[index] == 0 && !ground[index])
        .collect();
    while let Some(index) = queue.pop() {
        removed[index] = true;
        for above in 0..count {
            if supports[above] & bit(index) == 0 || removed[above] {
                continue;
            }
            counts[above] -= 1;
            if counts[above] == 0 && !ground[above] {
                queue.push(above);
            }
        }
    }
    let mut fixed = 0u32;
    for (index, &group) in groups.iter().enumerate() {
        if !removed[index] {
            fixed |= group;
        }
    }
    fixed
}

/// 静止格位集：没有晶体时 `collapse` 跳过静止判定，全部格位都活动。
fn fixed_cells(board: Board) -> u32 {
    if board.crystals == 0 {
        0
    } else {
        stationary(board)
    }
}

/// `Rules.collapse` 的位集版本；按高度上限截断，空结果返回 `None`。
fn collapse(board: Board) -> Option<[u32; 4]> {
    let fixed = fixed_cells(board);
    let moving = board.occupied & !fixed & !board.crystals;
    let mut result = Board::default();
    for index in 0..CELLS {
        if fixed & bit(index) != 0 {
            result.insert(index, board.kind(index));
        }
    }
    let moving_board = Board {
        occupied: moving,
        pins: board.pins & moving,
        crystals: 0,
    };
    // 屏障指针只前进；活动块按最小格位升序处理，因此落点单调。
    let mut barrier = next_fixed(fixed, 0);
    let mut tops = [-1i32; 4];
    for group in components(moving_board) {
        let source = group.trailing_zeros() as usize / 4;
        while let Some(index) = barrier {
            if index / 4 >= source {
                break;
            }
            let q = index % 4;
            tops[q] = tops[q].max((index / 4) as i32);
            barrier = next_fixed(fixed, index + 1);
        }
        let mut landing = 0i32;
        for (q, top) in tops.iter().enumerate() {
            if group & column_mask(q) != 0 {
                landing = landing.max(top + 1);
            }
        }
        let kind = if board.pins & group != 0 { PIN } else { NORMAL };
        for (q, top) in tops.iter_mut().enumerate() {
            if group & column_mask(q) == 0 {
                continue;
            }
            *top = landing;
            let index = landing as usize * 4 + q;
            if index < CELLS {
                result.insert(index, kind);
            }
        }
    }
    if result.occupied == 0 {
        None
    } else {
        Some(result.to_columns())
    }
}

#[inline]
fn column_mask(q: usize) -> u32 {
    let mut mask = 0u32;
    for z in 0..MAX_HEIGHT {
        mask |= bit(z * 4 + q);
    }
    mask
}

/// 从 `from` 起找下一个格位；返回格位索引。
#[inline]
fn next_fixed(fixed: u32, from: usize) -> Option<usize> {
    let mut index = from;
    while index < CELLS {
        if fixed & bit(index) != 0 {
            return Some(index);
        }
        index += 1;
    }
    None
}

/// `Rules(4, 5).pin`：按删前底层掩码补针，删顶层及相连融合组，上移后结算重力。
///
/// 输入输出都是四列、自底向上每层 2 位；结果为 `None` 时整厂按全空（四列全 0）返回。
pub(crate) fn pin(columns: [u32; 4]) -> [u32; 4] {
    let original = Board::from_columns(&columns);
    let mut vanished = 0u32;
    for group in components(original.only_crystals()) {
        if group & TOP_ROW != 0 {
            vanished |= group;
        }
    }
    let keep = !(TOP_ROW | vanished);
    let needles = original.occupied & GROUND_ROW;
    let shifted = Board {
        occupied: ((original.occupied & keep) << 4) | needles,
        pins: ((original.pins & keep) << 4) | needles,
        crystals: (original.crystals & keep) << 4,
    };
    collapse(shifted).unwrap_or([0u32; 4])
}
