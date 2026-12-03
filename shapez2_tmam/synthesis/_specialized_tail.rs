//! 四象限五层零针残余的精确尾针分类。候选列只缓存局部兼容条件。

use std::collections::HashMap;

use super::_specialized_guard::is_double;
use super::_specialized_pin_image::Image;
use super::_specialized_pin_physics::pin;
use super::{
    CRYSTAL, EMPTY, NORMAL, PIN, admissible, advance_stack_height, cell, minimal_start, place,
    replay_hybrid, stable_half, support_class,
};

pub(super) type Shape = [u32; 4];
const HEIGHT: usize = 5;
const TOP: usize = HEIGHT - 1;
const LOW: u32 = (1 << (2 * TOP)) - 1;

#[derive(Clone, Copy)]
struct Source {
    low: u32,
    extra: u8,
    falling_normal: u8,
    falls: u32,
    landings: u16,
    cap: bool,
}

struct Column {
    crystals: u8,
    limit: Option<usize>,
    prefixes: Vec<u32>,
    sources: Vec<Source>,
}

pub(super) struct Tables {
    columns: Vec<Column>,
    check_image: bool,
}

fn crystals(word: u32) -> u8 {
    (0..HEIGHT).fold(0, |mask, z| {
        mask | (u8::from(cell(word, z) == CRYSTAL) << z)
    })
}

fn limit(word: u32) -> Option<usize> {
    let [base, a, b, c, d] = std::array::from_fn(|z| cell(word, z));
    if base == CRYSTAL || (b == CRYSTAL && a == EMPTY) {
        return None;
    }
    if base == PIN {
        return Some(5);
    }
    let room = [base, a, b, c].iter().filter(|&&v| v == EMPTY).count() >= 2;
    if a == CRYSTAL || b == CRYSTAL || ((c == CRYSTAL || d == CRYSTAL) && !room) {
        return None;
    }
    Some(3)
}

fn sources(target: u32, forced: u8, allowed: &[u32]) -> Vec<Source> {
    let base = cell(target, 0);
    if base == CRYSTAL {
        return Vec::new();
    }
    let new_pin = base == PIN;
    let retained: Vec<_> = (0..HEIGHT)
        .filter_map(|z| match cell(target, z) {
            NORMAL => Some((z, NORMAL)),
            PIN if z != 0 => Some((z, PIN)),
            _ => None,
        })
        .collect();
    let mut result = Vec::new();
    for &low in allowed {
        if (cell(low, 0) != EMPTY) != new_pin {
            continue;
        }
        let original = crystals(low);
        let extra = original & !forced;
        if original & forced != forced || extra & ((forced << 1) | (forced >> 1)) != 0 {
            continue;
        }
        let mut from = (0..TOP).filter_map(|z| match cell(low, z) {
            kind @ (NORMAL | PIN) => Some((z, kind)),
            _ => None,
        });
        let mut falling_normal = 0;
        let mut falls = 0;
        let mut landings = 0;
        let compatible = retained.iter().all(|&(z, material)| {
            let Some((r, kind)) = from.next() else {
                return false;
            };
            if kind != material || z > r + 1 || (z..=r).any(|k| forced & (1 << k) != 0) {
                return false;
            }
            if z < r + 1 {
                falls |= 1 << (4 * (r + 1));
                landings |= (z as u16) << (3 * r);
                if material == NORMAL {
                    falling_normal |= 1 << r;
                }
            }
            true
        });
        if compatible && from.next().is_none() {
            result.push(Source {
                low,
                extra,
                falling_normal,
                falls,
                landings,
                cap: forced & (1 << (TOP - 1)) == 0 && admissible(place(low, TOP, CRYSTAL), HEIGHT),
            });
        }
    }
    result
}

impl Tables {
    pub(super) fn new(check_image: bool) -> Self {
        let four: Vec<_> = (0..=LOW).filter(|&word| admissible(word, HEIGHT)).collect();
        Self {
            check_image,
            columns: (0..1024)
                .map(|word| {
                    let mask = crystals(word);
                    let maximum = limit(word);
                    let sources = if maximum.is_some() {
                        sources(word, mask >> 1, &four)
                    } else {
                        Vec::new()
                    };
                    Column {
                        crystals: mask,
                        limit: maximum,
                        sources,
                        prefixes: Vec::new(),
                    }
                })
                .collect::<Vec<_>>(),
        }
        .with_prefixes()
    }

    fn with_prefixes(mut self) -> Self {
        for word in 0..1024u32 {
            let Some(limit) = self.get(word).limit else {
                continue;
            };
            let mut prefixes = Vec::new();
            let minimum = self.get(word).crystals;
            let mut previous = None;
            for height in 0..=HEIGHT {
                let prefix = word & ((1 << (2 * height)) - 1);
                if previous == Some(prefix) {
                    continue;
                }
                previous = Some(prefix);
                let column = self.get(prefix);
                if column.crystals == minimum
                    && (0..height).filter(|&z| cell(word, z) != EMPTY).count() <= limit
                    && !column.sources.is_empty()
                {
                    prefixes.push(prefix);
                }
            }
            self.columns[word as usize].prefixes = prefixes;
        }
        self
    }

    pub(super) fn restrict(mut self, pairs: &str) -> Self {
        let mut permit = vec![std::collections::BTreeSet::new(); self.columns.len()];
        for line in pairs.lines() {
            let (target, source) = line
                .split_once(' ')
                .expect("来源表须为列词与来源低四层两列");
            let target: usize = target.parse().expect("列词须为整数");
            let source: u32 = source.parse().expect("来源须为整数");
            assert!(
                target < self.columns.len() && source <= LOW,
                "来源表含越界局部解 {target} {source}"
            );
            permit[target].insert(source);
        }
        for (column, keys) in self.columns.iter_mut().zip(permit) {
            column.sources.retain(|item| keys.contains(&item.low));
        }
        self.with_prefixes()
    }

    pub(super) fn possible_column(&self, word: u32) -> bool {
        !self.get(word).prefixes.is_empty()
    }

    pub(super) fn possible_height(&self, target: Shape) -> bool {
        self.bounds(target).1 != 0
    }

    fn get(&self, word: u32) -> &Column {
        &self.columns[word as usize]
    }

    fn bounds(&self, target: Shape) -> (u8, usize) {
        let union = target
            .iter()
            .fold(0, |sum, &col| sum | self.get(col).crystals);
        let bound = if union & 0b11100 == 0 || union & 1 != 0 {
            0
        } else if union & 0b11 == 0 && union & (1 << TOP) != 0 {
            2
        } else {
            1
        };
        (union, bound)
    }
}

fn visit_four<T: Copy, U>(
    columns: [&[T]; 4],
    mut visit: impl FnMut([T; 4]) -> Option<U>,
) -> Option<U> {
    for &a in columns[0] {
        for &b in columns[1] {
            for &c in columns[2] {
                for &d in columns[3] {
                    if let Some(result) = visit([a, b, c, d]) {
                        return Some(result);
                    }
                }
            }
        }
    }
    None
}

fn minimum_prefix(target: Shape, table: &Tables) -> Shape {
    let mut heights =
        target.map(|word| u8::BITS as usize - table.get(word).crystals.leading_zeros() as usize);
    for z in (0..HEIGHT).rev() {
        let states: [u8; 4] = std::array::from_fn(|q| {
            let kind = cell(target[q], z);
            if z < heights[q] || kind == EMPTY {
                0
            } else {
                (if kind == PIN { 3 } else { 1 })
                    + u8::from(z == 0 || cell(target[q], z - 1) != EMPTY)
            }
        });
        heights = std::array::from_fn(|q| {
            advance_stack_height(
                heights[q],
                z + 1,
                states[q],
                states[(q + 3) % 4],
                states[(q + 1) % 4],
                states[(q + 2) % 4],
            )
        });
    }
    std::array::from_fn(|q| target[q] & ((1 << (2 * heights[q])) - 1))
}

#[derive(Clone, Copy)]
pub(super) struct Step {
    pub(super) source: Shape,
    pub(super) pushed: Shape,
}

#[derive(Clone, Copy)]
pub(super) struct Plan {
    pub(super) start: Shape,
    pub(super) cut: usize,
    pub(super) first: Step,
    pub(super) second: Option<Step>,
}

impl Plan {
    fn verify(self, target: Shape) {
        assert!(
            self.start != [0; 4]
                && (0..2).all(|i| {
                    let q = (self.cut + 2 * i) % 4;
                    let r = (q + 1) % 4;
                    admissible(self.start[q], HEIGHT)
                        && admissible(self.start[r], HEIGHT)
                        && stable_half(self.start[q], self.start[r], HEIGHT)
                })
        );
        assert!(replay_hybrid(&self.start, &self.first.source, HEIGHT));
        assert_eq!(
            pin(self.first.source),
            self.first.pushed,
            "first source {:?}, target {target:?}",
            self.first.source
        );
        let output = if let Some(second) = self.second {
            assert!(replay_hybrid(&self.first.pushed, &second.source, HEIGHT));
            assert_eq!(
                pin(second.source),
                second.pushed,
                "second source {:?}, target {target:?}",
                second.source
            );
            second.pushed
        } else {
            self.first.pushed
        };
        assert!(replay_hybrid(&output, &target, HEIGHT));
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct Work {
    pub(super) attempts: u64,
    pub(super) width: u64,
    pub(super) prefixes: u64,
    pub(super) images: u64,
    pub(super) closure: u64,
}

impl Work {
    fn record(&mut self, width: u64) {
        self.attempts += 1;
        self.width = self.width.max(width);
    }

    fn add(&mut self, other: Self) {
        self.attempts += other.attempts;
        self.width = self.width.max(other.width);
        self.prefixes += other.prefixes;
        self.images += other.images;
        self.closure += other.closure;
    }
}

fn direct_source(template: Shape, pushed: Shape, work: &mut Work) -> Option<Plan> {
    for cut in 0..2 {
        work.closure += 1;
        work.record(cut as u64 + 1);
        if let Some(start) = minimal_start(&template, HEIGHT, cut, true) {
            let source = std::array::from_fn(|q| {
                if cell(template[q], TOP) == NORMAL && cell(start[q], TOP) == EMPTY {
                    template[q] & LOW
                } else {
                    template[q]
                }
            });
            return Some(Plan {
                start,
                cut,
                first: Step { source, pushed },
                second: None,
            });
        }
    }
    None
}

// 每个 worker 独占定长前态缓存。命中时仍累计未缓存的逻辑尝试数。
#[derive(Default)]
pub(super) struct Memo(HashMap<(Shape, usize), (Option<Plan>, Work)>);

impl Memo {
    fn predecessors(
        &mut self,
        pushed: Shape,
        depth: usize,
        table: &Tables,
        work: &mut Work,
    ) -> Option<Plan> {
        let key = (pushed, depth);
        if let Some(&(plan, saved)) = self.0.get(&key) {
            work.add(saved);
            return plan;
        }
        let mut saved = Work::default();
        let plan = predecessors(pushed, depth, table, &mut saved, self);
        if self.0.len() >= 262_144 {
            self.0.clear();
        }
        self.0.insert(key, (plan, saved));
        work.add(saved);
        plan
    }
}

fn search(
    target: Shape,
    depth: usize,
    table: &Tables,
    work: &mut Work,
    memo: &mut Memo,
) -> Option<Plan> {
    let (_, bound) = table.bounds(target);
    let cols = target.map(|word| table.get(word).prefixes.as_slice());
    if bound < depth
        || cols.iter().any(|col| col.is_empty())
        || !support_class(&target, HEIGHT, true, false)
    {
        return None;
    }
    let minimum = minimum_prefix(target, table);
    let mut prefix_width = 0;
    visit_four(cols, |pushed| {
        if (0..4).any(|q| pushed[q] & minimum[q] != minimum[q]) {
            return None;
        }
        prefix_width += 1;
        work.prefixes += 1;
        work.record(prefix_width);
        if !support_class(&pushed, HEIGHT, true, false) || !replay_hybrid(&pushed, &target, HEIGHT)
        {
            return None;
        }
        memo.predecessors(pushed, depth, table, work)
    })
}

fn predecessors(
    pushed: Shape,
    depth: usize,
    table: &Tables,
    work: &mut Work,
    memo: &mut Memo,
) -> Option<Plan> {
    let image = Image::new(pushed);
    let forced = pushed.map(|word| table.get(word).crystals >> 1);
    let choices: [Vec<Source>; 4] = std::array::from_fn(|q| {
        let neighbor = (forced[(q + 1) % 4] | forced[(q + 3) % 4]) & !forced[q];
        table
            .get(pushed[q])
            .sources
            .iter()
            .copied()
            .filter(|item| (item.extra | item.falling_normal) & neighbor == 0)
            .collect()
    });
    let mut lower_width = 0;
    visit_four(choices.each_ref().map(Vec::as_slice), |items| {
        lower_width += 1;
        work.record(lower_width);
        let low = items.map(|item| item.low);
        let landings = items.map(|item| item.landings);
        let falls = (0..4).fold(0, |bits, q| bits | (items[q].falls << q));
        let allowed = (0..4).fold(0, |bits, q| bits | (u8::from(items[q].cap) << q));
        let representative = std::array::from_fn(|q| {
            if items[q].cap {
                place(low[q], TOP, CRYSTAL)
            } else {
                low[q]
            }
        });
        work.images += 1;
        work.record(1);
        let matches = |source| {
            let accepted = image.accepts(source, landings, falls);
            if table.check_image {
                assert_eq!(
                    accepted,
                    pin(source) == pushed,
                    "source {source:?}, pushed {pushed:?}"
                );
            }
            accepted
        };
        if !matches(representative) {
            return None;
        }
        let mut mask = allowed;
        let mut cap_width = 0;
        loop {
            let template = std::array::from_fn(|q| {
                place(
                    low[q],
                    TOP,
                    if mask & (1 << q) != 0 {
                        CRYSTAL
                    } else {
                        NORMAL
                    },
                )
            });
            cap_width += 1;
            work.record(cap_width);
            if mask == allowed || {
                work.images += 1;
                work.record(1);
                matches(template)
            } {
                let plan = if depth == 1 {
                    direct_source(template, pushed, work)
                } else {
                    descend(low, template, mask, pushed, table, work, memo)
                };
                if plan.is_some() {
                    return plan;
                }
            }
            if mask == 0 {
                return None;
            }
            mask = (mask - 1) & allowed;
        }
    })
}

fn descend(
    low: Shape,
    template: Shape,
    mask: u8,
    pushed: Shape,
    table: &Tables,
    work: &mut Work,
    memo: &mut Memo,
) -> Option<Plan> {
    if template.iter().any(|&word| table.get(word).limit.is_none())
        || !support_class(&template, HEIGHT, true, true)
    {
        return None;
    }
    let mut member_width = 0;
    let normal = [EMPTY, NORMAL];
    let needle = [EMPTY, NORMAL, PIN];
    let crystal = [CRYSTAL];
    let domains = std::array::from_fn(|q| -> &[u8] {
        if mask & (1 << q) != 0 {
            &crystal
        } else if cell(low[q], TOP - 1) != EMPTY {
            &needle
        } else {
            &normal
        }
    });
    visit_four(domains, |top| {
        member_width += 1;
        work.record(member_width);
        let source = std::array::from_fn(|q| place(low[q], TOP, top[q]));
        search(source, 1, table, work, memo).map(|mut plan| {
            plan.second = Some(Step { source, pushed });
            plan
        })
    })
}

pub(super) fn classify(
    target: Shape,
    table: &Tables,
    memo: &mut Memo,
    first_depth: usize,
) -> (Option<Plan>, Work) {
    let mut work = Work::default();
    let (_, bound) = table.bounds(target);
    let plan =
        (first_depth..=bound).find_map(|depth| search(target, depth, table, &mut work, memo));
    if let Some(plan) = plan {
        plan.verify(target);
    }
    (plan, work)
}

pub(super) fn classify_guarded(
    target: Shape,
    table: &Tables,
    double: &Tables,
    memo: &mut Memo,
    double_memo: &mut Memo,
) -> (Option<Plan>, Work) {
    let mut work = Work::default();
    let plan = if table.bounds(target).1 == 2 && is_double(target) {
        search(target, 2, double, &mut work, double_memo)
    } else {
        search(target, 1, table, &mut work, memo)
    };
    if let Some(plan) = plan {
        plan.verify(target);
    }
    (plan, work)
}

#[derive(Default)]
pub(super) struct Census {
    counts: [u64; 3],
    attempts: [Vec<u64>; 3],
    widths: [Vec<u64>; 3],
    positive_examples: [Vec<(Shape, Plan)>; 2],
    double_proofs: Vec<(Shape, Plan)>,
    witnesses: std::collections::BTreeMap<(usize, usize, u32, u32), u64>,
    worst: [(u64, Shape); 3],
    prefixes: u64,
    images: u64,
    closure: u64,
}

fn increment(histogram: &mut Vec<u64>, value: u64) {
    let value = value as usize;
    if value >= histogram.len() {
        histogram.resize(value + 1, 0);
    }
    histogram[value] += 1;
}

impl Census {
    pub(super) fn record(&mut self, target: Shape, (plan, work): (Option<Plan>, Work)) {
        let class = plan.map_or(0, |p| if p.second.is_some() { 2 } else { 1 });
        self.counts[class] += 1;
        self.prefixes += work.prefixes;
        self.images += work.images;
        self.closure += work.closure;
        increment(&mut self.attempts[class], work.attempts);
        increment(&mut self.widths[class], work.width);
        if work.attempts > self.worst[class].0 {
            self.worst[class] = (work.attempts, target);
        }
        if let Some(plan) = plan {
            if class == 2 {
                self.double_proofs.push((target, plan));
            }
            let examples = &mut self.positive_examples[class - 1];
            if examples.len() < 4 {
                examples.push((target, plan));
            }
            for (pass, step) in [Some(plan.first), plan.second]
                .into_iter()
                .flatten()
                .enumerate()
            {
                for q in 0..4 {
                    *self
                        .witnesses
                        .entry((class, pass, step.pushed[q], step.source[q]))
                        .or_default() += 1;
                }
            }
        }
    }

    pub(super) fn merge(&mut self, other: Self) {
        self.prefixes += other.prefixes;
        self.images += other.images;
        self.closure += other.closure;
        for class in 0..3 {
            self.counts[class] += other.counts[class];
            if self.worst[class].0 < other.worst[class].0 {
                self.worst[class] = other.worst[class];
            }
            for (hist, incoming) in [
                (&mut self.attempts[class], &other.attempts[class]),
                (&mut self.widths[class], &other.widths[class]),
            ] {
                hist.resize(hist.len().max(incoming.len()), 0);
                for (here, add) in hist.iter_mut().zip(incoming) {
                    *here += add;
                }
            }
        }
        for (into, from) in self
            .positive_examples
            .iter_mut()
            .zip(other.positive_examples)
        {
            into.extend(from.into_iter().take(4 - into.len()));
        }
        self.double_proofs.extend(other.double_proofs);
        for (pair, count) in other.witnesses {
            *self.witnesses.entry(pair).or_default() += count;
        }
    }

    pub(super) fn print(&self) {
        fn sparse(rows: &[Vec<u64>; 3]) -> String {
            rows.iter()
                .map(|hist| {
                    format!(
                        "[{}]",
                        hist.iter()
                            .enumerate()
                            .filter(|&(_, &n)| n != 0)
                            .map(|(i, n)| format!("[{i},{n}]"))
                            .collect::<Vec<_>>()
                            .join(",")
                    )
                })
                .collect::<Vec<_>>()
                .join(",")
        }
        fn proofs<'a>(items: impl Iterator<Item = &'a (Shape, Plan)>) -> String {
            items
                .map(|(target, plan)| format!(r#"{{"target":{target:?},"plan":{}}}"#, plan.json()))
                .collect::<Vec<_>>()
                .join(",")
        }
        let witnesses = self
            .witnesses
            .iter()
            .map(|(&(class, pass, a, b), &n)| format!("[{class},{pass},{a},{b},{n}]"))
            .collect::<Vec<_>>()
            .join(",");
        println!(
            r#"{{"line":"tails","counts":{:?},"attempts":[{}],"widths":[{}],"prefixes":{},"images":{},"closures":{},"examples":[{}],"local_witnesses":[{}],"worst_attempts":[{}],"double_proofs":[{}]}}"#,
            self.counts,
            sparse(&self.attempts),
            sparse(&self.widths),
            self.prefixes,
            self.images,
            self.closure,
            proofs(self.positive_examples.iter().flatten()),
            witnesses,
            self.worst
                .iter()
                .map(|(n, target)| format!("[{n},{target:?}]"))
                .collect::<Vec<_>>()
                .join(","),
            proofs(self.double_proofs.iter()),
        );
    }
}

impl Plan {
    pub(super) fn json(self) -> String {
        fn pair(step: Step) -> String {
            format!("[{:?},{:?}]", step.source, step.pushed)
        }
        let steps = [Some(self.first), self.second]
            .into_iter()
            .flatten()
            .map(pair)
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#"{{"start":{:?},"cut":{},"steps":[{}]}}"#,
            self.start, self.cut, steps
        )
    }
}
