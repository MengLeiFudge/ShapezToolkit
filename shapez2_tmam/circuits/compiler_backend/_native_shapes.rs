//! 虚拟图形加工。部件下标在一次加工中保留原有融合身份。

pub type Cell = u16;
pub const EMPTY: Cell = u16::from_le_bytes(*b"--");
const PIN: Cell = u16::from_le_bytes(*b"P-");

#[derive(Clone, Copy)]
struct Part {
    z: usize,
    q: usize,
    cell: Cell,
}

fn crystal(cell: Cell) -> bool {
    cell as u8 == b'c'
}

fn unfold(cells: &[Cell], quadrants: usize) -> Vec<Part> {
    cells
        .iter()
        .enumerate()
        .filter_map(|(i, &cell)| {
            (cell != EMPTY).then_some(Part {
                z: i / quadrants,
                q: i % quadrants,
                cell,
            })
        })
        .collect()
}

fn fold(parts: impl Iterator<Item = Part>, quadrants: usize) -> Vec<Cell> {
    let mut cells = Vec::new();
    for part in parts {
        let end = (part.z + 1) * quadrants;
        if end > cells.len() {
            cells.resize(end, EMPTY);
        }
        cells[part.z * quadrants + part.q] = part.cell;
    }
    cells
}

fn connected(a: Part, b: Part, quadrants: usize) -> bool {
    let distance = a.q.abs_diff(b.q);
    if a.z == b.z && (distance == 1 || distance == quadrants - 1) {
        a.cell != PIN && b.cell != PIN
    } else {
        crystal(a.cell) && crystal(b.cell) && a.q == b.q && a.z.abs_diff(b.z) == 1
    }
}

fn groups(parts: &[Part], mut pending: Vec<usize>, quadrants: usize) -> Vec<Vec<usize>> {
    let mut groups = Vec::new();
    let mut member = vec![false; parts.len()];
    while let Some(&first) = pending.first() {
        let mut group = vec![first];
        member[first] = true;
        loop {
            let before = group.len();
            for &i in &pending {
                if !member[i]
                    && group
                        .iter()
                        .any(|&j| connected(parts[i], parts[j], quadrants))
                {
                    group.push(i);
                    member[i] = true;
                }
            }
            if group.len() == before {
                break;
            }
        }
        pending.retain(|&i| !member[i]);
        groups.push(group);
    }
    groups
}

fn fused(parts: &[Part], quadrants: usize) -> Vec<Vec<usize>> {
    groups(
        parts,
        (0..parts.len())
            .filter(|&i| crystal(parts[i].cell))
            .collect(),
        quadrants,
    )
}

fn collapse(
    mut parts: Vec<Part>,
    keep: Vec<usize>,
    fused: &[Vec<usize>],
    quadrants: usize,
    height: usize,
) -> Vec<Cell> {
    let mut retained = vec![false; parts.len()];
    for &i in &keep {
        retained[i] = true;
    }
    let mut shattered = vec![false; parts.len()];
    for group in fused {
        if group.iter().any(|&i| !retained[i]) {
            for &i in group {
                shattered[i] = true;
            }
        }
    }
    let initial = groups(&parts, keep, quadrants);
    let mut falling = Vec::new();
    for mut group in initial {
        let before = group.len();
        group.retain(|&i| !shattered[i]);
        if before == group.len() {
            falling.push(group);
        } else {
            falling.extend(groups(&parts, group, quadrants));
        }
    }
    // 记录每个支撑格所属的组。下落后只重拆原组，按原模型追加到队尾。
    let span = parts.iter().map(|p| p.z + 1).max().unwrap_or(0) * quadrants;
    let mut occupied = vec![usize::MAX; span];
    loop {
        occupied.fill(usize::MAX);
        for (g, group) in falling.iter().enumerate() {
            for &i in group {
                let p = parts[i];
                occupied[p.z * quadrants + p.q] = g;
            }
        }
        let next = falling.iter().enumerate().position(|(g, group)| {
            group.iter().all(|&i| {
                let p = parts[i];
                if p.z == 0 {
                    return false;
                }
                let below = occupied[(p.z - 1) * quadrants + p.q];
                below == usize::MAX || below == g
            })
        });
        let Some(next) = next else { break };
        let mut group = falling.remove(next);
        let before = group.len();
        for &i in &group {
            parts[i].z -= 1;
        }
        group.retain(|&i| !crystal(parts[i].cell));
        if group.len() == before {
            falling.push(group);
        } else {
            falling.extend(groups(&parts, group, quadrants));
        }
    }
    fold(
        falling
            .into_iter()
            .flatten()
            .map(|i| parts[i])
            .filter(|p| p.z < height),
        quadrants,
    )
}

pub fn analyze(a: &[Cell], quadrants: usize) -> (Vec<Cell>, Option<u8>) {
    let cell = a[0];
    if cell == EMPTY {
        return (Vec::new(), None);
    }
    let mut part = vec![EMPTY; quadrants];
    part[0] = if cell == PIN {
        PIN
    } else {
        u16::from_le_bytes([cell as u8, b'u'])
    };
    (part, (cell != PIN).then_some((cell >> 8) as u8))
}

pub fn unstack(a: &[Cell], quadrants: usize) -> (Vec<Cell>, Vec<Cell>) {
    let (bottom, top) = a.split_at(a.len() - quadrants);
    let end = bottom
        .iter()
        .rposition(|&cell| cell != EMPTY)
        .map_or(0, |i| (i / quadrants + 1) * quadrants);
    let upper = if top.iter().any(|&cell| cell != EMPTY) {
        top.to_vec()
    } else {
        Vec::new()
    };
    (bottom[..end].to_vec(), upper)
}

pub fn rotate(a: &[Cell], quadrants: usize, clockwise: bool) -> Vec<Cell> {
    fold(
        unfold(a, quadrants).into_iter().map(|mut p| {
            p.q = (p.q + if clockwise { 1 } else { quadrants - 1 }) % quadrants;
            p
        }),
        quadrants,
    )
}

pub fn cut(a: &[Cell], quadrants: usize, height: usize, right: bool) -> Vec<Cell> {
    let parts = unfold(a, quadrants);
    let keep = (0..parts.len())
        .filter(|&i| (parts[i].q < quadrants / 2) == right)
        .collect();
    let fused = fused(&parts, quadrants);
    collapse(parts, keep, &fused, quadrants, height)
}

pub fn pin(a: &[Cell], quadrants: usize, height: usize) -> Vec<Cell> {
    let mut parts = unfold(a, quadrants);
    let fused = fused(&parts, quadrants);
    let mut keep = Vec::new();
    let mut pins = Vec::new();
    for (i, p) in parts.iter_mut().enumerate() {
        if p.z + 1 < height {
            if p.z == 0 {
                pins.push(Part {
                    z: 0,
                    q: p.q,
                    cell: PIN,
                });
            }
            p.z += 1;
            keep.push(i);
        }
    }
    keep.extend(parts.len()..parts.len() + pins.len());
    parts.extend(pins);
    collapse(parts, keep, &fused, quadrants, height)
}

pub fn stack(a: &[Cell], b: &[Cell], quadrants: usize, height: usize) -> Vec<Cell> {
    let mut parts = unfold(a, quadrants);
    parts.extend(unfold(b, quadrants).into_iter().map(|mut p| {
        p.z += height + 1;
        p
    }));
    let keep = (0..parts.len()).collect();
    collapse(parts, keep, &[], quadrants, height)
}

pub fn swap(a: &[Cell], b: &[Cell], quadrants: usize, height: usize) -> (Vec<Cell>, Vec<Cell>) {
    fn cross(left: &[Cell], right: &[Cell], quadrants: usize) -> Vec<Cell> {
        fold(
            unfold(left, quadrants)
                .into_iter()
                .chain(unfold(right, quadrants)),
            quadrants,
        )
    }
    let left_a = cut(a, quadrants, height, false);
    let right_a = cut(a, quadrants, height, true);
    let left_b = cut(b, quadrants, height, false);
    let right_b = cut(b, quadrants, height, true);
    (
        cross(&left_b, &right_a, quadrants),
        cross(&right_b, &left_a, quadrants),
    )
}

pub fn paint(a: &[Cell], dye: u8, quadrants: usize) -> Vec<Cell> {
    let top = a.len() / quadrants - 1;
    fold(
        unfold(a, quadrants).into_iter().map(|mut p| {
            if p.z == top && matches!(p.cell as u8, b'C' | b'R' | b'S' | b'W') {
                p.cell = u16::from_le_bytes([p.cell as u8, dye]);
            }
            p
        }),
        quadrants,
    )
}

pub fn crystallize(a: &[Cell], dye: u8) -> Vec<Cell> {
    a.iter()
        .map(|&cell| {
            if cell == EMPTY || cell == PIN {
                u16::from_le_bytes([b'c', dye])
            } else {
                cell
            }
        })
        .collect()
}
