//! 原生端口相邻连接，保留 Python 并查集的代表编号与合并顺序。

use std::collections::HashMap;
use std::slice;

type Pivot = [i64; 4];
const DIRECTIONS: [(i64, i64); 4] = [(1, 0), (0, 1), (-1, 0), (0, -1)];

fn root(parent: &mut [u32], mut node: u32) -> u32 {
    while parent[node as usize] != node {
        let next = parent[parent[node as usize] as usize];
        parent[node as usize] = next;
        node = next;
    }
    node
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_connect_pins(
    entries: *const [i64; 5],
    entry_count: usize,
    templates: *const [i64; 6],
    template_count: usize,
    output: *mut u32,
    terminal_count: usize,
) {
    let entries = unsafe { slice::from_raw_parts(entries, entry_count) };
    let templates = unsafe { slice::from_raw_parts(templates, template_count) };
    let parents = unsafe { slice::from_raw_parts_mut(output, terminal_count) };
    let mut groups: Vec<(Pivot, Vec<(u32, i64)>)> = Vec::with_capacity(terminal_count);
    let mut by_pivot = HashMap::with_capacity(terminal_count);
    let mut first = 0;
    for &[x, y, z, start, end] in entries {
        let ports = &templates[start as usize..end as usize];
        for (port, &[dx, dy, dz, face, category, anchor]) in ports.iter().enumerate() {
            let pivot = [x + dx, y + dy, z + dz, face];
            let i = *by_pivot.entry(pivot).or_insert_with(|| {
                groups.push((pivot, Vec::new()));
                groups.len() - 1
            });
            let id = first + port;
            parents[id] = (first + anchor as usize) as u32;
            groups[i].1.push((id as u32, category));
        }
        first += ports.len();
    }
    for &([x, y, z, direction], ref nodes) in &groups {
        let (dx, dy) = DIRECTIONS[direction as usize];
        let opposite = [x + dx, y + dy, z, (direction + 2) % 4];
        let Some(&other) = by_pivot.get(&opposite) else {
            continue;
        };
        for &(node, category) in nodes {
            for &(other_node, other_category) in &groups[other].1 {
                if category == 2 || other_category == 2 || category != other_category {
                    let a = root(parents, node);
                    let b = root(parents, other_node);
                    parents[a as usize] = b;
                }
            }
        }
    }
    for id in 0..terminal_count {
        parents[id] = root(parents, id as u32);
    }
}
