//! 缓存独立周期信号源的真实批更新，将主网表的空批次留给静默快进。

use super::{Broadcast, Engine, RING, WIDTH};

pub(super) type Snapshot = [[u32; 2]; WIDTH];

pub(super) struct Clock {
    pub(super) selected: Vec<bool>,
    pub(super) private: Vec<bool>,
    frontier: Vec<bool>,
    nodes: Vec<usize>,
    lanes: Vec<usize>,
    period: usize,
    pub(super) cached: Option<Cached>,
}

#[derive(PartialEq)]
pub(super) struct Signature {
    ports: Vec<(Snapshot, bool)>,
    radio: Vec<[u32; RING]>,
    inputs: Vec<(usize, u32)>,
    external: Vec<u32>,
    last_width: usize,
    offset: usize,
}

pub(super) struct Cached {
    pub(super) pattern: Vec<u8>,
    pub(super) signature: Signature,
    pub(super) events: Vec<Event>,
}

pub(super) struct Event {
    pub(super) offset: usize,
    pub(super) rank: usize,
    pub(super) memory: Snapshot,
}

impl Clock {
    fn new(engine: &Engine, roots: &[u32], period: usize) -> Option<Self> {
        if period < RING || period % RING != 0 || roots.is_empty() {
            return None;
        }
        let mut selected = vec![false; engine.nodes.len()];
        let mut stack: Vec<_> = roots.iter().map(|&index| index as usize).collect();
        let mut lanes = LaneSet::new(engine.radio.len());
        while let Some(rank) = stack.pop() {
            if std::mem::replace(selected.get_mut(rank)?, true) {
                continue;
            }
            let node = engine.nodes[rank];
            stack.extend(
                engine.terms[node.ends[0]..node.ends[2]]
                    .iter()
                    .map(|source| source / 2)
                    .filter(|&source| source < engine.nodes.len()),
            );
            if matches!(node.op, 18 | 19) {
                let lane = node.config as usize;
                if lanes.insert(lane) {
                    stack.extend(&engine.radio[lane].tx);
                }
            }
        }
        // 同时接管只受该时钟及常量驱动的分支，包括布线和本地相位译码。
        // 碰到数据输入或无线端点就停下，分支末端按原节点顺序交还主回放。
        let mut downstream: Vec<usize> = selected
            .iter()
            .enumerate()
            .filter_map(|(i, &used)| used.then_some(i))
            .collect();
        while let Some(rank) = downstream.pop() {
            for &reader in &engine.readers[rank] {
                let node = engine.nodes[reader];
                if selected[reader] || matches!(node.op, 18 | 19) {
                    continue;
                }
                let parents = &engine.terms[node.ends[0]..node.ends[2]];
                if parents.iter().map(|source| source / 2).all(|source| {
                    source >= engine.nodes.len() || selected[source] || engine.nodes[source].op == 1
                }) {
                    selected[reader] = true;
                    downstream.push(reader);
                    for source in parents.iter().map(|source| source / 2) {
                        if source < engine.nodes.len()
                            && !selected[source]
                            && engine.nodes[source].op == 1
                        {
                            selected[source] = true;
                        }
                    }
                }
            }
        }
        let nodes: Vec<_> = selected
            .iter()
            .enumerate()
            .filter_map(|(i, &used)| used.then_some(i))
            .collect();
        let mut private = vec![false; engine.radio.len()];
        for &slot in &lanes.indices {
            let radio = &engine.radio[slot];
            if !radio.tx.is_empty() {
                if radio.rx.iter().any(|&rank| !selected[rank]) {
                    return None;
                }
                private[slot] = true;
            }
        }
        let mut frontier = vec![false; engine.nodes.len()];
        for &rank in &nodes {
            frontier[rank] = engine.readers[rank].iter().any(|&reader| !selected[reader]);
        }
        Some(Self {
            selected,
            private,
            frontier,
            period,
            nodes,
            lanes: lanes.indices,
            cached: None,
        })
    }

    pub(super) fn signature(
        &self,
        engine: &Engine,
        start: i64,
        ticks: usize,
        trace: u8,
    ) -> Option<Signature> {
        if ticks != self.period || trace != 0 || engine.radio_end != Some(start) {
            return None;
        }
        let mut radio = Vec::new();
        for &slot in &self.lanes {
            let lane = &engine.radio[slot];
            if lane.manual || lane.dirty || self.private[slot] && lane.input.is_some() {
                return None;
            }
            let mut values = [0; RING];
            for (offset, value) in values.iter_mut().enumerate() {
                let tick = start - RING as i64 + offset as i64;
                let (stamp, signal) = lane.event(tick.rem_euclid(RING as i64) as usize, start);
                if stamp == tick {
                    *value = signal;
                } else if self.private[slot] || lane.input.is_some() {
                    return None;
                }
            }
            radio.push(values);
        }
        Some(Signature {
            ports: self
                .nodes
                .iter()
                .map(|&rank| (engine.memory[rank], engine.flagged[rank]))
                .collect(),
            radio,
            inputs: engine.radio_inputs.clone(),
            external: engine.external.clone(),
            last_width: engine.last_width,
            offset: start.rem_euclid(RING as i64) as usize,
        })
    }

    pub(super) fn pause(&self, engine: &mut Engine) {
        engine.pending.retain(|&rank| {
            if self.selected[rank] {
                engine.flagged[rank] = false;
                false
            } else {
                true
            }
        });
    }

    pub(super) fn resume(&self, engine: &mut Engine, start: i64, signature: &Signature) {
        let end = start + self.period as i64;
        for (&rank, &(memory, pending)) in self.nodes.iter().zip(&signature.ports) {
            engine.memory[rank] = memory;
            if pending {
                engine.flag(rank);
            }
        }
        for (&slot, values) in self.lanes.iter().zip(&signature.radio) {
            if !self.private[slot] {
                continue;
            }
            let lane = &mut engine.radio[slot];
            for (offset, &value) in values.iter().enumerate() {
                let tick = end - RING as i64 + offset as i64;
                lane.events[tick.rem_euclid(RING as i64) as usize] = (tick, value);
            }
            lane.live = lane.live.map(|live| Broadcast {
                start: live.start.max(start - RING as i64) + self.period as i64,
                value: live.value,
            });
            // 下一批若改回普通推进，依旧从真实延迟环重新评估接收器。
            lane.watch_until = lane.watch_until.max(end.saturating_add(RING as i64));
        }
        for &slot in &self.lanes {
            if self.private[slot] {
                engine.watch_radio(slot, end, end.saturating_add(RING as i64));
            }
        }
    }
}

struct LaneSet {
    seen: Vec<bool>,
    indices: Vec<usize>,
}

impl LaneSet {
    fn new(len: usize) -> Self {
        Self {
            seen: vec![false; len],
            indices: Vec::new(),
        }
    }

    fn insert(&mut self, slot: usize) -> bool {
        if std::mem::replace(&mut self.seen[slot], true) {
            return false;
        }
        self.indices.push(slot);
        true
    }
}

pub(super) struct ClockBatch<'a> {
    pub(super) clock: &'a Clock,
    pub(super) actions: &'a [Event],
    pub(super) recording: Option<(&'a mut Vec<Event>, usize)>,
}

impl ClockBatch<'_> {
    pub(super) fn replaying(&self) -> bool {
        self.recording.is_none()
    }

    pub(super) fn record(&mut self, rank: usize, memory: Snapshot) {
        if let Some((events, offset)) = &mut self.recording {
            if self.clock.frontier[rank] {
                events.push(Event {
                    offset: *offset,
                    rank,
                    memory,
                });
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_periodic_clock(
    engine: &mut Engine,
    roots: *const u32,
    count: usize,
    period: usize,
) -> bool {
    engine.clock = Clock::new(
        engine,
        unsafe { std::slice::from_raw_parts(roots, count) },
        period,
    );
    engine.clock.is_some()
}
