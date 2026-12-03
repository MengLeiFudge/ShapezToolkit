//! 列 A 约束下的精确顶针像测试。接受路径另由通用物理重放。

use super::_specialized_tail::Shape;

const GROUND: u32 = 15;
const TOP: u32 = 15 << 16;
const LEFT: u32 = 0x11111;
const RIGHT: u32 = 0x88888;
const NO_LANDING: u16 = 7;

#[derive(Clone, Copy)]
pub(super) struct Image {
    occupied: u32,
    pins: u32,
    crystals: u32,
}

const fn material_columns() -> [Image; 1024] {
    let empty = Image {
        occupied: 0,
        pins: 0,
        crystals: 0,
    };
    let mut columns = [empty; 1024];
    let mut word = 1;
    while word < columns.len() {
        let mut z = 0;
        while z < 5 {
            let flag = 1 << (4 * z);
            match (word >> (2 * z)) & 3 {
                0 => {}
                1 => columns[word].occupied |= flag,
                2 => {
                    columns[word].occupied |= flag;
                    columns[word].pins |= flag;
                }
                3 => {
                    columns[word].occupied |= flag;
                    columns[word].crystals |= flag;
                }
                _ => unreachable!(),
            }
            z += 1;
        }
        word += 1;
    }
    columns
}

static COLUMNS: [Image; 1024] = material_columns();

#[inline]
fn horizontal(bits: u32) -> u32 {
    ((bits & !RIGHT) << 1) | ((bits & RIGHT) >> 3) | ((bits & !LEFT) >> 1) | ((bits & LEFT) << 3)
}

impl Image {
    pub(super) fn new(columns: Shape) -> Self {
        let mut out = Self {
            occupied: 0,
            pins: 0,
            crystals: 0,
        };
        for (q, word) in columns.into_iter().enumerate() {
            let data = COLUMNS[word as usize];
            out.occupied |= data.occupied << q;
            out.pins |= data.pins << q;
            out.crystals |= data.crystals << q;
        }
        out
    }

    /// 核对已有列来源序及下落高度；所有列须符合 A，顶针像须保留晶体。
    pub(super) fn accepts(&self, source: Shape, landings: [u16; 4], falls: u32) -> bool {
        let original = Self::new(source);
        let mut vanished = original.crystals & TOP;
        loop {
            let new = vanished
                | ((horizontal(vanished) | (vanished << 4) | (vanished >> 4)) & original.crystals);
            if new == vanished {
                break;
            }
            vanished = new;
        }
        let remain = !(TOP | vanished);
        let needles = original.occupied & GROUND;
        let occupied = ((original.occupied & remain) << 4) | needles;
        let pins = ((original.pins & remain) << 4) | needles;
        let crystals = (original.crystals & remain) << 4;
        if self.crystals & !crystals != 0 {
            return false;
        }
        let fixed = (occupied & !(falls | crystals)) | self.crystals;
        let solid = occupied & !pins;
        let mut reached = needles;
        loop {
            let new = reached
                | (horizontal(reached & solid) & solid)
                | ((reached << 4) & occupied)
                | (((reached & crystals) >> 4) & crystals);
            if new & !fixed != 0 {
                return false;
            }
            if new == reached {
                if new != fixed {
                    return false;
                }
                break;
            }
            reached = new;
        }
        self.accepts_landing(falls, pins, landings)
    }

    fn accepts_landing(&self, mut falls: u32, pins: u32, landings: [u16; 4]) -> bool {
        while falls != 0 {
            let position = falls.trailing_zeros() as usize;
            let row = position / 4;
            let first = 1u32 << position;
            let level = |q| (landings[q] >> (3 * (row - 1))) & NO_LANDING;
            let height = level(position % 4);
            let mut block = first;
            if pins & first == 0 {
                let ordinary = falls & !pins & (GROUND << (4 * row));
                for _ in 0..3 {
                    block |= horizontal(block) & ordinary;
                }
            }
            falls &= !block;
            let cols = block >> (4 * row);
            if (0..4).any(|q| cols & (1 << q) != 0 && level(q) != height) {
                return false;
            }
            if height != 0 && (self.occupied >> (4 * (height - 1))) & cols == 0 {
                return false;
            }
        }
        true
    }
}
