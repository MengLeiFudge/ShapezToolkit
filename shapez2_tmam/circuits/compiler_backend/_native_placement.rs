//! 对有线布局的候选原点批量验位并按原有规则打分。

use crate::parallel::ordered_chunks;
use std::slice;

#[repr(C)]
pub struct Request {
    width: usize,
    height: usize,
    ideal: [i32; 3],
    wide: bool,
    xs: *const i32,
    x_count: usize,
    ys: *const i32,
    y_count: usize,
    low: i32,
    high: i32,
    turns: [usize; 5],
    layer_zero: [bool; 4],
    tracks_count: usize,
}

// 调用期间指针均指向调用方持有的只读缓冲区。评分线程只读请求和这些切片。
unsafe impl Sync for Request {}

type Position = [i32; 3];
type Candidate = (i32, i32, bool, [i32; 4]);
const OUTSIDE: i32 = -3;
const OCCUPIED: i32 = -2;
const MARGIN: i32 = 2;

fn cell(grid: &[i32], req: &Request, [x, y, z]: Position) -> i32 {
    let (x, y) = (x + MARGIN, y + MARGIN);
    if x < 0 || x as usize >= req.width || y < 0 || y as usize >= req.height || !(0..3).contains(&z)
    {
        return OUTSIDE;
    }
    grid[(y as usize * req.width + x as usize) * 3 + z as usize]
}

/// 候选的几何约束已按旋转和各同构单元展平，只有第一个单元的引脚参与距离评分。
#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_rank_placements(
    req: &Request,
    grid: *const i32,
    footprint: *const [i32; 6],
    tracks: *const Position,
    output: *mut [i32; 7],
    kept: *mut usize,
) -> usize {
    let xs = unsafe { slice::from_raw_parts(req.xs, req.x_count) };
    let ys = unsafe { slice::from_raw_parts(req.ys, req.y_count) };
    let grid = unsafe { slice::from_raw_parts(grid, req.width * req.height * 3) };
    let footprint = unsafe { slice::from_raw_parts(footprint, req.turns[4]) };
    let tracks = unsafe { slice::from_raw_parts(tracks, req.tracks_count) };
    let score = |xs: &[i32]| score_candidates(req, xs, ys, grid, footprint, tracks);
    // 按候选平面坐标和引脚线点数估算工作量，小批次留在调用线程以摊销线程启动成本。
    let distance_work = xs.len() * ys.len() * tracks.len();
    let mut candidates = if distance_work >= 1_000_000 {
        ordered_chunks(xs, score).into_iter().flatten().collect()
    } else {
        score(xs)
    };
    finish(req, &mut candidates, output, kept)
}

fn score_candidates(
    req: &Request,
    xs: &[i32],
    ys: &[i32],
    grid: &[i32],
    footprint: &[[i32; 6]],
    tracks: &[Position],
) -> Vec<Candidate> {
    let mut candidates = Vec::new();
    let [tx, ty, tz] = req.ideal;
    for &x in xs {
        for &y in ys {
            for z in req.low..req.high {
                for turn in 0..4 {
                    let constraints = &footprint[req.turns[turn]..req.turns[turn + 1]];
                    if constraints.is_empty() || (req.layer_zero[turn] && z != 0) {
                        continue;
                    }
                    let fits = constraints.iter().all(|&[dx, dy, dz, net, _, _]| {
                        let value = cell(grid, req, [x + dx, y + dy, z + dz]);
                        value == 0 || value == net
                    });
                    if !fits {
                        continue;
                    }
                    let mut align = 2 * (x - tx).abs() + 3 * (y - ty).abs() + 8 * (z - tz).abs();
                    if req.wide {
                        let neighbours =
                            [[x + 2, y, z], [x - 2, y, z], [x, y + 2, z], [x, y - 2, z]];
                        align += 6 * neighbours
                            .into_iter()
                            .filter(|&p| cell(grid, req, p) == OCCUPIED)
                            .count() as i32;
                    }
                    let distance: i32 = constraints
                        .iter()
                        .map(|&[dx, dy, dz, _, begin, end]| {
                            tracks[begin as usize..end as usize]
                                .iter()
                                .map(|&[a, b, c]| {
                                    (x + dx - a).abs() + (y + dy - b).abs() + 4 * (z + dz - c).abs()
                                })
                                .min()
                                .unwrap_or(0)
                        })
                        .sum();
                    candidates.push((distance + align, align, turn != 0, [x, y, z, turn as i32]));
                }
            }
        }
    }
    candidates
}

fn finish(
    req: &Request,
    candidates: &mut [Candidate],
    output: *mut [i32; 7],
    kept: *mut usize,
) -> usize {
    let tz = req.ideal[2];
    candidates.sort_unstable();
    // 保留前 24 项，并在后续项中优先留出最多 12 个其他建筑层的候选。
    let first = candidates.len().min(24);
    let mut alternatives = [usize::MAX; 12];
    for (place, (index, _)) in alternatives
        .iter_mut()
        .zip(candidates.iter().enumerate().filter(|(_, c)| c.3[2] != tz))
    {
        *place = index;
    }
    let mut order = (0..first)
        .chain(
            alternatives
                .into_iter()
                .filter(|&i| i != usize::MAX && i >= first),
        )
        .chain((first..candidates.len()).filter(|i| !alternatives.contains(i)));
    let limit = candidates.len().min(36);
    let output = unsafe { slice::from_raw_parts_mut(output, limit) };
    for (row, index) in output.iter_mut().zip(&mut order) {
        let (score, align, rotated, [x, y, z, turn]) = candidates[index];
        *row = [score, align, i32::from(rotated), x, y, z, turn];
    }
    unsafe { *kept = limit };
    candidates.len()
}
