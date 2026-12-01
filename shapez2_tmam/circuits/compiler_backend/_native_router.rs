//! 有界岛内寻路。Python 负责检查整条路径的占位并提交建筑。

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::slice;

const BLOCKED: u32 = 1;
const OWN: u32 = 2;
const OTHER: u32 = 4;
const MULTIPLE: u32 = 8;
const PAD: u32 = 16;
const GOAL: u32 = 32;
const SOLID: u32 = 1 << 18;
const SIDES: u32 = 6;
const SENDERS: u32 = 10;
const RECEIVERS: u32 = 14;
const DIRECTIONS: [(i32, i32); 4] = [(1, 0), (0, 1), (-1, 0), (0, -1)];
const VIA_PORTS: [usize; 3] = [2, 0, 3];

type Site = (i32, i32, i32);

#[repr(C)]
pub struct Request {
    width: i32,
    height: i32,
    start: u32,
    facing: usize,
    budget: usize,
    preferred: i32,
    flywire: bool,
    heuristic: bool,
}

type Queue = BinaryHeap<Reverse<(u32, usize, u32, u32)>>;

pub struct Workspace {
    queue: Queue,
    visits: Vec<(u32, u32)>,
    parents: Vec<(u32, u32)>,
    generation: u32,
}

impl Workspace {
    fn new(count: usize) -> Self {
        Self {
            queue: Queue::new(),
            visits: vec![(0, 0); count],
            parents: vec![(0, 0); count],
            generation: 0,
        }
    }

    fn reset(&mut self) {
        self.queue.clear();
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.visits.fill((0, 0));
            self.generation = 1;
        }
    }
}

struct Search<'a> {
    request: &'a Request,
    cells: &'a [u32],
    history: &'a [u32],
    low: Site,
    high: Site,
    workspace: &'a mut Workspace,
    sequence: usize,
}

impl Search<'_> {
    fn site(&self, index: u32) -> Site {
        let xy = index as i32 / 3;
        (
            xy % self.request.width,
            xy / self.request.width,
            index as i32 % 3,
        )
    }

    fn index(&self, (x, y, z): Site) -> Option<u32> {
        (x >= 0 && x < self.request.width && y >= 0 && y < self.request.height)
            .then(|| ((y * self.request.width + x) * 3 + z) as u32)
    }

    fn cell(&self, site: Site) -> u32 {
        self.index(site)
            .map_or(BLOCKED, |index| self.cells[index as usize])
    }

    fn distance_to_box(&self, (x, y, z): Site) -> u32 {
        let (a, b, c) = self.low;
        let (d, e, f) = self.high;
        2 * ((a - x).max(x - d).max(0) + (b - y).max(y - e).max(0) + (c - z).max(z - f).max(0))
            as u32
    }

    fn reach(&mut self, point: u32, site: Site, cost: u32, edge: u32) {
        let Some(index) = self.index(site) else {
            return;
        };
        let workspace = &mut self.workspace;
        let distance = workspace.visits[point as usize].1 + cost + self.history[index as usize];
        let (epoch, best) = &mut workspace.visits[index as usize];
        if *epoch != workspace.generation || distance < *best {
            *epoch = workspace.generation;
            *best = distance;
            workspace.parents[index as usize] = (point, edge);
            let heuristic = if self.request.heuristic {
                self.distance_to_box(site)
            } else {
                0
            };
            self.sequence += 1;
            self.workspace.queue.push(Reverse((
                distance + heuristic,
                self.sequence,
                index,
                distance,
            )));
        }
    }

    fn free_pair(
        &self,
        (x, y, z): Site,
        (a, b, _): Site,
        (dx, dy): (i32, i32),
        turn: usize,
    ) -> bool {
        let sender = 1 << (SENDERS + turn as u32);
        let receiver = 1 << (RECEIVERS + turn as u32);
        (2..=5).all(|gap| {
            self.cell((a + gap * dx, b + gap * dy, z)) & sender == 0
                && self.cell((x - gap * dx, y - gap * dy, z)) & receiver == 0
        })
    }

    fn expand(&mut self, point: u32) {
        let (x, y, z) = self.site(point);
        let preferred = self.request.preferred;
        let step_cost = if preferred < 0 || preferred == z {
            1
        } else {
            5
        };
        for step in 0..4 {
            let direction = (self.request.facing + step) % 4;
            let (dx, dy) = DIRECTIONS[direction];
            let (a, b) = (x + dx, y + dy);
            let crossing = ((1 << ((direction + 1) % 4)) | (1 << ((direction + 3) % 4))) << SIDES;
            for span in 1.. {
                let site = (x + span * dx, y + span * dy, z);
                let cell = self.cell(site);
                if cell & BLOCKED != 0 {
                    break;
                }
                if cell & OTHER == 0 || cell & OWN != 0 {
                    if cell & MULTIPLE == 0 {
                        self.reach(point, site, step_cost * span as u32, direction as u32);
                    }
                    break;
                }
                if cell & (PAD | MULTIPLE) != 0 || cell & (15 << SIDES) != crossing {
                    break;
                }
            }
            if self.cell((a, b, z)) & (BLOCKED | OWN | OTHER) != 0 {
                continue;
            }
            if self.request.flywire {
                let turn = (direction + 2) % 4;
                for gap in 2..=5 {
                    let sender = (a + gap * dx, b + gap * dy, z);
                    let next = (sender.0 + dx, sender.1 + dy, z);
                    if self.cell(sender) & (BLOCKED | OWN | OTHER) != 0
                        || self.cell(next) & (BLOCKED | OTHER) != 0
                    {
                        continue;
                    }
                    if (1..gap)
                        .any(|i| self.cell((a + i * dx, b + i * dy, z)) & (SOLID | OTHER) != 0)
                        && self.free_pair(sender, (a, b, z), (dx, dy), turn)
                    {
                        self.reach(point, next, 4 * step_cost, 4 + direction as u32);
                    }
                }
            }
            let other_levels = match z {
                0 => [1, 2],
                1 => [0, 2],
                _ => [1, 0],
            };
            for other in other_levels {
                let (lo, hi) = (z.min(other), z.max(other));
                if (lo..=hi).any(|level| self.cell((a, b, level)) & (BLOCKED | OWN | OTHER) != 0) {
                    continue;
                }
                for (kind, upper_port) in VIA_PORTS.into_iter().enumerate() {
                    let (entry, exit) = if z == lo {
                        (2, upper_port)
                    } else {
                        (upper_port, 2)
                    };
                    let rotation = (direction + 6 - entry) % 4;
                    let (u, v) = DIRECTIONS[(exit + rotation) % 4];
                    let next = (a + u, b + v, other);
                    if self.cell(next) & (BLOCKED | OTHER) == 0 {
                        self.reach(
                            point,
                            next,
                            7 + (hi - lo) as u32,
                            8 + (3 * direction + kind) as u32,
                        );
                    }
                }
            }
        }
    }

    fn run(&mut self, output: &mut [u32]) -> usize {
        let start = self.request.start;
        let mut budget = self.request.budget;
        self.workspace.visits[start as usize] = (self.workspace.generation, 0);
        self.workspace.queue.push(Reverse((0, 0, start, 0)));
        while let Some(Reverse((_, _, point, distance))) = self.workspace.queue.pop() {
            if self.workspace.visits[point as usize].1 != distance {
                continue;
            }
            if self.cells[point as usize] & GOAL != 0 {
                let mut cursor = point;
                let mut length = 0;
                while cursor != start {
                    let (parent, edge) = self.workspace.parents[cursor as usize];
                    output[length..length + 3].copy_from_slice(&[cursor, parent, edge]);
                    length += 3;
                    cursor = parent;
                }
                return length;
            }
            if budget == 0 {
                break;
            }
            budget -= 1;
            self.expand(point);
        }
        0
    }
}

/// # Safety
/// 两个只读数组各有 `width * height * 3` 个词，输出数组有其三倍空间。
#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_route_v1(
    request: &Request,
    cells: *const u32,
    history: *const u32,
    output: *mut u32,
    bounds: *const i32,
) -> usize {
    let mut workspace = Workspace::new((request.width * request.height * 3) as usize);
    unsafe { shapez_route_workspace(&mut workspace, request, cells, history, output, bounds) }
}

#[unsafe(no_mangle)]
pub extern "C" fn shapez_router_new(count: usize) -> *mut Workspace {
    Box::into_raw(Box::new(Workspace::new(count)))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_router_free(workspace: *mut Workspace) {
    drop(unsafe { Box::from_raw(workspace) });
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_route_workspace(
    workspace: &mut Workspace,
    request: &Request,
    cells: *const u32,
    history: *const u32,
    output: *mut u32,
    bounds: *const i32,
) -> usize {
    workspace.reset();
    let count = workspace.visits.len();
    let cells = unsafe { slice::from_raw_parts(cells, count) };
    let history = unsafe { slice::from_raw_parts(history, count) };
    let output = unsafe { slice::from_raw_parts_mut(output, count * 3) };
    let bounds = unsafe { slice::from_raw_parts(bounds, 6) };
    let mut search = Search {
        request,
        cells,
        history,
        low: (bounds[0], bounds[1], bounds[2]),
        high: (bounds[3], bounds[4], bounds[5]),
        workspace,
        sequence: 0,
    };
    search.run(output)
}
