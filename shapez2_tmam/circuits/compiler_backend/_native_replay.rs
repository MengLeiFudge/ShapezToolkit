//! 单线程信号批更新。Python 只编排网表、传输输入和读取结果。

use crate::shapes::{self, Cell};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::slice;

#[path = "_native_replay_checkpoint.rs"]
mod checkpoint;
#[path = "_native_replay_clock.rs"]
mod clock;
use clock::{Cached, Clock, ClockBatch};

const WIDTH: usize = 4;
const DELAY: i64 = 12;
const RING: usize = 2 * DELAY as usize;
const NULL: u32 = 0;
const CONFLICT: u32 = 1;
type Ports = [u32; 2];
type Event = (i64, u32);
const ABSENT: Event = (i64::MIN, NULL);

#[derive(Clone, Eq, Hash, PartialEq)]
enum Signal {
    Null,
    Conflict,
    Integer(bool, Vec<u8>), // 负号和无前导零的大端绝对值
    Color(u8),
    Shape(Vec<Cell>),
}

impl Signal {
    fn parse(bytes: &[u8]) -> Self {
        match bytes[0] {
            b'n' => Self::Null,
            b'!' => Self::Conflict,
            b'i' => Self::Integer(bytes[1] != 0, bytes[2..].to_vec()),
            b'c' => Self::Color(bytes[1]),
            b's' => Self::Shape(
                bytes[1..]
                    .chunks_exact(2)
                    .map(|c| u16::from_le_bytes([c[0], c[1]]))
                    .collect(),
            ),
            _ => unreachable!(),
        }
    }

    fn encode(&self) -> Vec<u8> {
        match self {
            Self::Null => vec![b'n'],
            Self::Conflict => vec![b'!'],
            Self::Integer(negative, value) => [b'i', u8::from(*negative)]
                .into_iter()
                .chain(value.iter().copied())
                .collect(),
            Self::Color(dye) => vec![b'c', *dye],
            Self::Shape(cells) => [b's']
                .into_iter()
                .chain(cells.iter().flat_map(|cell| cell.to_le_bytes()))
                .collect(),
        }
    }
}

#[derive(Clone, Copy)]
struct Node {
    op: u32,
    config: u32,
    ends: [usize; 3],
}

#[derive(Clone, Copy)]
struct Broadcast {
    start: i64,
    value: u32,
}

struct RadioLane {
    events: [Event; RING],
    // 等值广播一直延伸到全局批边界，按查询的时间槽还原时间戳。
    live: Option<Broadcast>,
    input: Option<u32>,
    tx: Vec<usize>,
    rx: Vec<usize>,
    dirty: bool,
    manual: bool,
    watch_from: i64,
    watch_until: i64,
}

impl RadioLane {
    fn new() -> Self {
        Self {
            events: [ABSENT; RING],
            live: None,
            input: None,
            tx: Vec::new(),
            rx: Vec::new(),
            dirty: false,
            manual: false,
            watch_from: i64::MAX,
            watch_until: i64::MIN,
        }
    }

    fn event(&self, slot: usize, end: i64) -> Event {
        if let Some(live) = self.live {
            let latest = end - 1 - (end - 1 - slot as i64).rem_euclid(RING as i64);
            if latest >= live.start {
                return (latest, live.value);
            }
        }
        self.events[slot]
    }

    fn close(&mut self, end: i64) {
        if let Some(live) = self.live.take() {
            for tick in live.start.max(end - RING as i64)..end {
                self.events[tick.rem_euclid(RING as i64) as usize] = (tick, live.value);
            }
        }
    }
}

// 上一层记录下一层的非空字，始终按原节点 rank 从小到大取出。
struct RankQueue(Vec<Vec<u64>>);

impl RankQueue {
    fn new(mut ranks: usize) -> Self {
        let mut levels = Vec::new();
        loop {
            ranks = ranks.div_ceil(64).max(1);
            levels.push(vec![0; ranks]);
            if ranks == 1 {
                return Self(levels);
            }
        }
    }

    fn is_empty(&self) -> bool {
        self.0.last().unwrap()[0] == 0
    }

    fn push(&mut self, mut rank: usize) {
        for level in &mut self.0 {
            let word = &mut level[rank / 64];
            let empty = *word == 0;
            *word |= 1 << (rank % 64);
            if !empty {
                break;
            }
            rank /= 64;
        }
    }

    fn pop(&mut self) -> Option<usize> {
        if self.is_empty() {
            return None;
        }
        let mut first = 0;
        for level in self.0.iter().rev() {
            first = first * 64 + level[first].trailing_zeros() as usize;
        }
        let mut rank = first;
        for level in &mut self.0 {
            let word = &mut level[rank / 64];
            *word &= !(1 << (rank % 64));
            if *word != 0 {
                break;
            }
            rank /= 64;
        }
        Some(first)
    }
}

pub struct Engine {
    nodes: Vec<Node>,
    terms: Vec<usize>,
    readers: Vec<Vec<usize>>,
    memory: Vec<[Ports; WIDTH]>,
    values: Vec<Signal>,
    ids: HashMap<Signal, u32>,
    shapes: HashMap<(u32, u32, u32), Ports>,
    quadrants: usize,
    height: usize,
    external: Vec<u32>,
    pending: Vec<usize>,
    flagged: Vec<bool>,
    queue: RankQueue,
    queued: Vec<u32>,
    generation: u32,
    radio_slots: HashMap<u32, usize>,
    radio: Vec<RadioLane>,
    radio_end: Option<i64>,
    radio_inputs: Vec<(usize, u32)>,
    broadcasts: Vec<usize>,
    radio_watch: Vec<usize>,
    manual_lanes: Vec<usize>,
    clock: Option<Clock>,
    last_width: usize,
}

fn boolean(value: bool) -> u32 {
    2 + u32::from(value)
}

fn truth(value: u32) -> bool {
    value > 2
}

fn merge(a: u32, b: u32) -> u32 {
    if a == NULL {
        b
    } else if b == NULL || a == b {
        a
    } else {
        CONFLICT
    }
}

impl Engine {
    fn new(quadrants: usize, height: usize) -> Self {
        let mut engine = Self {
            nodes: Vec::new(),
            terms: Vec::new(),
            readers: Vec::new(),
            memory: Vec::new(),
            values: Vec::new(),
            ids: HashMap::new(),
            shapes: HashMap::new(),
            quadrants,
            height,
            external: Vec::new(),
            pending: Vec::new(),
            flagged: Vec::new(),
            queue: RankQueue::new(0),
            queued: Vec::new(),
            generation: 0,
            radio_slots: HashMap::new(),
            radio: Vec::new(),
            radio_end: None,
            radio_inputs: Vec::new(),
            broadcasts: Vec::new(),
            radio_watch: Vec::new(),
            manual_lanes: Vec::new(),
            clock: None,
            last_width: 2 * WIDTH,
        };
        for signal in [
            Signal::Null,
            Signal::Conflict,
            Signal::Integer(false, vec![]),
            Signal::Integer(false, vec![1]),
        ] {
            engine.intern(signal);
        }
        engine
    }

    fn configure(&mut self, rows: &[u32], terms: &[u32], external: usize) {
        let count = rows.len() / 5;
        self.terms = terms.iter().map(|&value| value as usize).collect();
        self.readers = vec![Vec::new(); count + external];
        self.clock = None;
        self.broadcasts.clear();
        self.radio_watch.clear();
        self.manual_lanes.clear();
        self.radio_end = None;
        self.radio_slots.clear();
        self.radio.clear();
        self.radio_inputs.clear();
        self.nodes = rows
            .chunks_exact(5)
            .enumerate()
            .map(|(i, row)| {
                let ends = [row[2] as usize, row[3] as usize, row[4] as usize];
                for &source in &self.terms[ends[0]..ends[2]] {
                    let list = &mut self.readers[source / 2];
                    if list.last() != Some(&i) {
                        list.push(i);
                    }
                }
                let mut config = row[1];
                if matches!(row[0], 18 | 19) {
                    let lane = self.radio_slot(config);
                    if row[0] == 18 {
                        self.radio[lane].rx.push(i);
                    } else {
                        self.radio[lane].tx.push(i);
                        self.mark_broadcast(lane);
                    }
                    config = lane as u32;
                }
                Node {
                    op: row[0],
                    config,
                    ends,
                }
            })
            .collect();
        self.external = vec![NULL; external];
        self.memory = vec![[[NULL; 2]; WIDTH]; count];
        self.pending = (0..count).collect();
        self.flagged = vec![true; count];
        self.queued = vec![0; count];
        self.queue = RankQueue::new(count);
    }

    fn intern(&mut self, value: Signal) -> u32 {
        if let Some(&id) = self.ids.get(&value) {
            return id;
        }
        let id = self.values.len() as u32;
        self.ids.insert(value.clone(), id);
        self.values.push(value);
        id
    }

    fn intern_shape(&mut self, cells: Vec<Cell>) -> u32 {
        if cells.is_empty() {
            NULL
        } else {
            self.intern(Signal::Shape(cells))
        }
    }

    fn compare(&self, a: u32, b: u32, mode: u32) -> Option<u32> {
        let result = match mode {
            1 => a == b,
            6 => a != b,
            _ => {
                let (Signal::Integer(negative, x), Signal::Integer(other_negative, y)) =
                    (&self.values[a as usize], &self.values[b as usize])
                else {
                    return Some(boolean(false));
                };
                let magnitude = x.len().cmp(&y.len()).then_with(|| x.cmp(y));
                let order = other_negative.cmp(negative).then(if *negative {
                    magnitude.reverse()
                } else {
                    magnitude
                });
                match mode {
                    2 => order != Ordering::Less,
                    3 => order == Ordering::Greater,
                    4 => order == Ordering::Less,
                    5 => order != Ordering::Greater,
                    _ => return None,
                }
            }
        };
        Some(boolean(result))
    }

    fn shape(&mut self, operation: u32, a: u32, b: u32) -> Ports {
        let binary = matches!(operation, 14..=17);
        let key = (operation, a, if binary { b } else { NULL });
        let Signal::Shape(cells) = &self.values[a as usize] else {
            return [NULL; 2];
        };
        if let Some(&ports) = self.shapes.get(&key) {
            return ports;
        }
        let (q, h) = (self.quadrants, self.height);
        let (first, second, color) = match operation {
            8 => {
                let (part, color) = shapes::analyze(cells, q);
                (part, Vec::new(), color)
            }
            9 => {
                let (lower, upper) = shapes::unstack(cells, q);
                (lower, upper, None)
            }
            10 | 11 => (shapes::rotate(cells, q, operation == 10), Vec::new(), None),
            12 => (shapes::cut(cells, q, h, true), Vec::new(), None),
            13 => (shapes::pin(cells, q, h), Vec::new(), None),
            14 | 15 => {
                let Signal::Shape(other) = &self.values[b as usize] else {
                    return [NULL; 2];
                };
                if operation == 14 {
                    (shapes::stack(cells, other, q, h), Vec::new(), None)
                } else {
                    let (left, right) = shapes::swap(cells, other, q, h);
                    (left, right, None)
                }
            }
            16 | 17 => {
                let Signal::Color(dye) = self.values[b as usize] else {
                    return [NULL; 2];
                };
                let result = if operation == 16 {
                    shapes::paint(cells, dye, q)
                } else {
                    shapes::crystallize(cells, dye)
                };
                (result, Vec::new(), None)
            }
            _ => unreachable!(),
        };
        let first = self.intern_shape(first);
        let second = if let Some(dye) = color {
            self.intern(Signal::Color(dye))
        } else {
            self.intern_shape(second)
        };
        let ports = [first, second];
        self.shapes.insert(key, ports);
        ports
    }

    fn flag(&mut self, rank: usize) {
        if !self.flagged[rank] {
            self.flagged[rank] = true;
            self.pending.push(rank);
        }
    }

    fn set_inputs(&mut self, inputs: &[u32]) {
        for (i, &value) in inputs.iter().enumerate() {
            if self.external[i] != value {
                self.external[i] = value;
                let source = i + self.nodes.len();
                for j in 0..self.readers[source].len() {
                    self.flag(self.readers[source][j]);
                }
            }
        }
    }

    fn data(&self, reference: usize, rank: usize, tick: i64) -> u32 {
        let source = reference / 2;
        if source >= self.nodes.len() {
            return self.external[source - self.nodes.len()];
        }
        let delay = if source < rank { 0 } else { self.last_width };
        if delay > WIDTH {
            NULL
        } else {
            self.memory[source][(tick as usize).wrapping_sub(delay) % WIDTH][reference % 2]
        }
    }

    fn arguments(&self, node: Node, rank: usize, tick: i64) -> Ports {
        let mut ports = [NULL; 2];
        for (i, port) in ports.iter_mut().enumerate() {
            for &source in &self.terms[node.ends[i]..node.ends[i + 1]] {
                *port = merge(*port, self.data(source, rank, tick));
                if *port == CONFLICT {
                    break;
                }
            }
        }
        ports
    }

    fn radio_slot(&mut self, channel: u32) -> usize {
        *self.radio_slots.entry(channel).or_insert_with(|| {
            let slot = self.radio.len();
            self.radio.push(RadioLane::new());
            slot
        })
    }

    fn radio_at(&self, channel: u32, slot: usize) -> Event {
        self.radio_slots.get(&channel).map_or(ABSENT, |&lane| {
            self.radio[lane].event(slot, self.radio_end.unwrap_or(0))
        })
    }

    fn delayed(&self, lane: usize, tick: i64) -> u32 {
        let (stamp, value) = self.radio[lane].event(
            tick.rem_euclid(RING as i64) as usize,
            self.radio_end.unwrap_or(0),
        );
        if stamp == tick { value } else { NULL }
    }

    fn watch_radio(&mut self, slot: usize, from: i64, until: i64) {
        let lane = &mut self.radio[slot];
        if from < until && !lane.rx.is_empty() {
            if lane.watch_from == i64::MAX {
                self.radio_watch.push(slot);
            }
            lane.watch_from = lane.watch_from.min(from);
            lane.watch_until = lane.watch_until.max(until);
        }
    }

    fn mark_broadcast(&mut self, slot: usize) {
        if !self.radio[slot].dirty {
            self.radio[slot].dirty = true;
            self.broadcasts.push(slot);
        }
    }

    fn manual_radio(&mut self, slot: usize) {
        if !self.radio[slot].manual {
            self.radio[slot].manual = true;
            self.manual_lanes.push(slot);
        }
        self.watch_radio(slot, i64::MIN, i64::MAX);
    }

    fn send(&mut self, channel: u32, slot: usize, event: Event) {
        let index = self.radio_slot(channel);
        self.manual_radio(index);
        let lane = &mut self.radio[index];
        lane.close(self.radio_end.unwrap_or(0));
        lane.events[slot] = event;
    }

    fn prepare_radio(&mut self, start: i64, inputs: &[u32]) {
        if let Some(end) = self.radio_end.filter(|&end| end != start) {
            for slot in 0..self.radio.len() {
                self.radio[slot].close(end);
                self.mark_broadcast(slot);
                if start < end {
                    self.manual_radio(slot);
                } else {
                    self.watch_radio(slot, start, start.saturating_add(DELAY + WIDTH as i64));
                }
            }
        }
        self.radio_end = Some(start);
        let mut mapped: Vec<_> = inputs
            .chunks_exact(2)
            .map(|entry| (self.radio_slot(entry[0]), entry[1]))
            .collect();
        mapped.sort_by_key(|&(slot, _)| slot);
        let previous = std::mem::take(&mut self.radio_inputs);
        for (slot, _) in previous {
            if mapped.binary_search_by_key(&slot, |&(key, _)| key).is_err() {
                self.radio[slot].input = None;
                self.mark_broadcast(slot);
            }
        }
        for &(slot, value) in &mapped {
            if self.radio[slot].input != Some(value) {
                self.radio[slot].input = Some(value);
                self.mark_broadcast(slot);
            }
        }
        self.radio_inputs = mapped;
    }

    fn receive_radio(&mut self, start: i64, stop: i64, parked: Option<&Clock>) {
        let mut i = 0;
        while i < self.radio_watch.len() {
            let slot = self.radio_watch[i];
            if start >= self.radio[slot].watch_until {
                self.radio[slot].watch_from = i64::MAX;
                self.radio[slot].watch_until = i64::MIN;
                self.radio_watch.swap_remove(i);
                continue;
            }
            if stop > self.radio[slot].watch_from {
                for j in 0..self.radio[slot].rx.len() {
                    let rank = self.radio[slot].rx[j];
                    if parked.is_none_or(|clock| !clock.selected[rank]) {
                        self.flag(rank);
                    }
                }
            }
            i += 1;
        }
    }

    fn broadcast_radio(&mut self, start: i64, stop: i64) {
        for i in 0..self.manual_lanes.len() {
            let slot = self.manual_lanes[i];
            self.mark_broadcast(slot);
        }
        while let Some(slot) = self.broadcasts.pop() {
            let lane = &mut self.radio[slot];
            lane.dirty = false;
            let mut values = [NULL; WIDTH];
            let width = (stop - start) as usize;
            let emitted = lane.input.is_some() || !lane.tx.is_empty();
            for (offset, value) in values[..width].iter_mut().enumerate() {
                let tick = start + offset as i64;
                *value = lane.input.unwrap_or_else(|| {
                    let (stamp, previous) = lane.events[tick.rem_euclid(RING as i64) as usize];
                    if lane.manual && stamp == tick {
                        previous
                    } else {
                        NULL
                    }
                });
                for &rank in &lane.tx {
                    *value = merge(*value, self.memory[rank][tick as usize % WIDTH][0]);
                }
            }
            let uniform = !lane.manual && values[..width].iter().all(|&value| value == values[0]);
            if uniform && emitted && lane.live.is_some_and(|live| live.value == values[0]) {
                continue;
            }
            lane.close(start);
            if uniform && emitted {
                lane.live = Some(Broadcast {
                    start,
                    value: values[0],
                });
            } else if emitted {
                for (offset, &value) in values[..width].iter().enumerate() {
                    let tick = start + offset as i64;
                    lane.events[tick.rem_euclid(RING as i64) as usize] = (tick, value);
                }
            }
            // 继续观察到变化通过延迟环，混合的旧四槽由 pending 自行收敛。
            self.watch_radio(
                slot,
                start.saturating_add(DELAY),
                stop.saturating_add(DELAY + WIDTH as i64),
            );
        }
        self.radio_end = Some(stop);
    }

    fn quiet_ticks(&self, start: i64, remaining: usize, parked: Option<&Clock>) -> usize {
        // 明确写入环槽的未来事件可能被正常批次覆盖，不能越过这些写回。
        if !self.pending.is_empty() || !self.broadcasts.is_empty() || !self.manual_lanes.is_empty()
        {
            return 0;
        }
        let mut limit = remaining.saturating_sub(if self.radio.is_empty() { 1 } else { RING });
        for &slot in &self.radio_watch {
            let lane = &self.radio[slot];
            if lane.watch_until > start
                && parked.is_none_or(|clock| {
                    !clock.private.get(slot).copied().unwrap_or(false)
                        && lane.rx.iter().any(|&rank| !clock.selected[rank])
                })
            {
                limit = limit.min(lane.watch_from.saturating_sub(start).max(0) as usize);
            }
        }
        limit
    }

    fn batch(
        &mut self,
        start: i64,
        width: usize,
        mut clock: Option<ClockBatch<'_>>,
    ) -> Result<(), u32> {
        let parked = clock
            .as_ref()
            .filter(|batch| batch.replaying())
            .map(|batch| batch.clock);
        let actions = clock.as_ref().map_or(&[][..], |batch| batch.actions);
        let mut actions = actions.iter().peekable();
        for action in actions.clone() {
            self.flag(action.rank);
        }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.queued.fill(0);
            self.generation = 1;
        }
        let stop = start + width as i64;
        self.receive_radio(start, stop, parked);
        for rank in self.pending.drain(..) {
            self.flagged[rank] = false;
            self.queued[rank] = self.generation;
            self.queue.push(rank);
        }
        while let Some(rank) = self.queue.pop() {
            let node = self.nodes[rank];
            let old = self.memory[rank];
            if actions.peek().is_some_and(|event| event.rank == rank) {
                self.memory[rank] = actions.next().unwrap().memory;
            } else if matches!(node.op, 0 | 19)
                && node.ends[2] == node.ends[0] + 1
                && node.ends[1] == node.ends[2]
                && self.terms[node.ends[0]] / 2 != rank
            {
                let reference = self.terms[node.ends[0]];
                let source = reference / 2;
                let port = reference % 2;
                let delay = if source < rank { 0 } else { self.last_width };
                let slots = if source >= self.nodes.len() {
                    [self.external[source - self.nodes.len()]; WIDTH]
                } else if delay > WIDTH {
                    [NULL; WIDTH]
                } else {
                    self.memory[source].map(|ports| ports[port])
                };
                let lag = if source < self.nodes.len() && delay <= WIDTH {
                    delay
                } else {
                    0
                };
                for tick in start..stop {
                    self.memory[rank][tick as usize % WIDTH] =
                        [slots[(tick as usize).wrapping_sub(lag) % WIDTH], NULL];
                }
            } else {
                for tick in start..stop {
                    let mut result = [NULL; 2];
                    if node.op == 1 {
                        result[0] = node.config;
                    } else if node.op == 18 {
                        result[0] = self.delayed(node.config as usize, tick - DELAY);
                    } else {
                        let [a, b] = self.arguments(node, rank, tick);
                        match node.op {
                            0 | 19 => result[0] = a,
                            2 => result[0] = if truth(b) { a } else { NULL },
                            3 => result[0] = boolean(!truth(a)),
                            4 => result[0] = boolean(truth(a) && truth(b)),
                            5 => result[0] = boolean(truth(a) || truth(b)),
                            6 => result[0] = boolean(truth(a) != truth(b)),
                            7 => result[0] = self.compare(a, b, node.config).ok_or(node.config)?,
                            op => result = self.shape(op, a, b),
                        }
                    }
                    self.memory[rank][tick as usize % WIDTH] = result;
                }
            }
            let slots = self.memory[rank];
            let mixed = slots.iter().any(|&v| v != slots[0]);
            let changed = slots != old;
            let cached = parked.is_some_and(|clock| clock.selected[rank]);
            if mixed && !cached {
                self.flag(rank);
            }
            if mixed || changed {
                if let Some(batch) = &mut clock {
                    batch.record(rank, slots);
                }
                if node.op == 19 && !cached {
                    self.mark_broadcast(node.config as usize);
                }
                for j in 0..self.readers[rank].len() {
                    let reader = self.readers[rank][j];
                    if parked.is_some_and(|clock| clock.selected[reader]) {
                        continue;
                    }
                    if mixed || reader <= rank {
                        self.flag(reader);
                    }
                    if changed && reader > rank && self.queued[reader] != self.generation {
                        self.queued[reader] = self.generation;
                        self.queue.push(reader);
                    }
                }
            }
        }
        self.last_width = width;
        self.broadcast_radio(start, stop);
        Ok(())
    }

    fn read(&self, points: &[u32], tick: i64, output: &mut [u32]) {
        for (value, &point) in output.iter_mut().zip(points) {
            let point = point as usize;
            *value = if point < self.nodes.len() {
                self.memory[point][tick as usize % WIDTH][0]
            } else {
                self.external[point - self.nodes.len()]
            };
        }
    }
}

// 这些 ABI 接口只接收 Python 包装层持有的句柄与连续缓冲区。
#[unsafe(no_mangle)]
pub extern "C" fn shapez_replay_new(quadrants: usize, height: usize) -> *mut Engine {
    Box::into_raw(Box::new(Engine::new(quadrants, height)))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_free(engine: *mut Engine) {
    drop(unsafe { Box::from_raw(engine) });
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_configure(
    engine: &mut Engine,
    rows: *const u32,
    count: usize,
    terms: *const u32,
    terms_len: usize,
    external: usize,
) {
    engine.configure(
        unsafe { slice::from_raw_parts(rows, count * 5) },
        unsafe { slice::from_raw_parts(terms, terms_len) },
        external,
    );
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_intern(
    engine: &mut Engine,
    bytes: *const u8,
    len: usize,
) -> u32 {
    engine.intern(Signal::parse(unsafe { slice::from_raw_parts(bytes, len) }))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_signal(engine: &Engine, id: u32, output: *mut u8) -> usize {
    let encoded = engine.values[id as usize].encode();
    if !output.is_null() {
        unsafe { std::ptr::copy_nonoverlapping(encoded.as_ptr(), output, encoded.len()) };
    }
    encoded.len()
}

#[unsafe(no_mangle)]
pub extern "C" fn shapez_replay_idle(engine: &Engine) -> bool {
    engine.pending.is_empty()
}

#[unsafe(no_mangle)]
pub extern "C" fn shapez_replay_send(
    engine: &mut Engine,
    channel: u32,
    slot: usize,
    stamp: i64,
    value: u32,
) {
    engine.send(channel, slot, (stamp, value));
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_radio(
    engine: &Engine,
    channel: u32,
    slot: usize,
    value: *mut u32,
) -> i64 {
    let (stamp, id) = engine.radio_at(channel, slot);
    unsafe { *value = id };
    stamp
}

#[repr(C)]
pub struct Replay {
    start: i64,
    ticks: usize,
    pattern: *const u8,
    pattern_len: usize,
    values: *const u32,
    points: *const u32,
    point_count: usize,
    radio: *const u32,
    radio_count: usize,
    trace: u8, // 0 末刻，1 逐刻，2 仅变化
    offsets: *mut usize,
    change_count: *mut usize,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_run(
    engine: &mut Engine,
    request: &Replay,
    output: *mut u32,
) -> u64 {
    let pattern = unsafe { slice::from_raw_parts(request.pattern, request.pattern_len) };
    let values = unsafe { slice::from_raw_parts(request.values, engine.external.len()) };
    let points = unsafe { slice::from_raw_parts(request.points, request.point_count) };
    let radio = unsafe { slice::from_raw_parts(request.radio, request.radio_count * 2) };
    let count = if request.trace == 0 { 1 } else { request.ticks };
    let output = unsafe { slice::from_raw_parts_mut(output, count * points.len()) };
    let offsets = if request.trace == 2 {
        unsafe { slice::from_raw_parts_mut(request.offsets, request.ticks) }
    } else {
        &mut []
    };
    let mut sample = vec![NULL; if request.trace == 2 { points.len() } else { 0 }];
    let mut changed: usize = 0;
    engine.set_inputs(values);
    engine.prepare_radio(request.start, radio);
    let mut learned_clock = engine.clock.take();
    let signature = learned_clock
        .as_ref()
        .and_then(|clock| clock.signature(engine, request.start, request.ticks, request.trace));
    let cached = learned_clock
        .as_ref()
        .and_then(|clock| clock.cached.as_ref())
        .filter(|cached| {
            signature.as_ref() == Some(&cached.signature) && cached.pattern == pattern
        });
    let parked = cached.and(learned_clock.as_ref());
    if let Some(clock) = parked {
        clock.pause(engine);
    }
    let mut recorded = Vec::new();
    let mut action = 0;
    let cycle: usize = pattern.iter().map(|&width| width as usize).sum();
    let mut spent = 0;
    let mut phase = 0;
    while spent < request.ticks {
        if request.trace == 0 || (request.trace == 2 && spent > 0) {
            let mut quiet =
                engine.quiet_ticks(request.start + spent as i64, request.ticks - spent, parked);
            if let Some(event) = cached.and_then(|cached| cached.events.get(action)) {
                quiet = quiet.min(event.offset - spent);
            }
            let skip = quiet / cycle * cycle;
            if skip > 0 {
                spent += skip;
                engine.radio_end = Some(request.start + spent as i64);
                engine.last_width = pattern[(phase + pattern.len() - 1) % pattern.len()] as usize;
            }
        }
        let width = usize::from(pattern[phase]).min(request.ticks - spent);
        let start = request.start + spent as i64;
        let clock_batch = if let (Some(cached), Some(clock)) = (cached, parked) {
            let first = action;
            while cached
                .events
                .get(action)
                .is_some_and(|event| event.offset == spent)
            {
                action += 1;
            }
            Some(ClockBatch {
                clock,
                actions: &cached.events[first..action],
                recording: None,
            })
        } else if signature.is_some() {
            learned_clock.as_ref().map(|clock| ClockBatch {
                clock,
                actions: &[],
                recording: Some((&mut recorded, spent)),
            })
        } else {
            None
        };
        if let Err(config) = engine.batch(start, width, clock_batch) {
            return u64::from(config) + 1;
        }
        if request.trace == 1 {
            for offset in 0..width {
                let row = (spent + offset) * points.len();
                engine.read(
                    points,
                    start + offset as i64,
                    &mut output[row..row + points.len()],
                );
            }
        } else if request.trace == 2 {
            let width_of_row = points.len();
            for offset in 0..width {
                engine.read(points, start + offset as i64, &mut sample);
                let previous = changed.saturating_sub(1) * width_of_row;
                if changed == 0 || output[previous..previous + width_of_row] != sample {
                    let row = changed * width_of_row;
                    output[row..row + width_of_row].copy_from_slice(&sample);
                    offsets[changed] = spent + offset;
                    changed += 1;
                }
            }
        }
        spent += width;
        phase = (phase + 1) % pattern.len();
    }
    if let (Some(clock), Some(cached)) = (parked, cached) {
        clock.resume(engine, request.start, &cached.signature);
    } else if let (Some(clock), Some(signature)) = (&mut learned_clock, signature) {
        if clock
            .signature(
                engine,
                request.start + request.ticks as i64,
                request.ticks,
                request.trace,
            )
            .as_ref()
            == Some(&signature)
        {
            clock.cached = Some(Cached {
                pattern: pattern.to_vec(),
                signature,
                events: recorded,
            });
        }
    }
    engine.clock = learned_clock;
    if request.trace == 0 {
        engine.read(points, request.start + request.ticks as i64 - 1, output);
    } else if request.trace == 2 {
        unsafe { *request.change_count = changed };
    }
    0
}
