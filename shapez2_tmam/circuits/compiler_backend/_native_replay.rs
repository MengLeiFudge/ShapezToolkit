//! 单线程信号批更新。Python 只编排网表、传输输入和读取结果。

use crate::shapes::{self, Cell};
use std::cmp::{Ordering, Reverse};
use std::collections::{BinaryHeap, HashMap};
use std::slice;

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
    queue: BinaryHeap<Reverse<usize>>,
    queued: Vec<u32>,
    generation: u32,
    radio: HashMap<u32, [Event; RING]>,
    transmitters: Vec<(usize, u32)>,
    receivers: Vec<usize>,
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
            queue: BinaryHeap::new(),
            queued: Vec::new(),
            generation: 0,
            radio: HashMap::new(),
            transmitters: Vec::new(),
            receivers: Vec::new(),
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
                match row[0] {
                    18 => self.receivers.push(i),
                    19 => self.transmitters.push((i, row[1])),
                    _ => (),
                }
                Node {
                    op: row[0],
                    config: row[1],
                    ends,
                }
            })
            .collect();
        self.external = vec![NULL; external];
        self.memory = vec![[[NULL; 2]; WIDTH]; count];
        self.pending = (0..count).collect();
        self.flagged = vec![true; count];
        self.queued = vec![0; count];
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

    fn radio_at(&self, channel: u32, slot: usize) -> Event {
        self.radio
            .get(&channel)
            .map_or(ABSENT, |events| events[slot])
    }

    fn send(&mut self, channel: u32, slot: usize, event: Event) {
        self.radio.entry(channel).or_insert([ABSENT; RING])[slot] = event;
    }

    fn batch(&mut self, start: i64, width: usize) -> Result<(), u32> {
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.queued.fill(0);
            self.generation = 1;
        }
        for j in 0..self.receivers.len() {
            self.flag(self.receivers[j]);
        }
        for rank in self.pending.drain(..) {
            self.flagged[rank] = false;
            self.queued[rank] = self.generation;
            self.queue.push(Reverse(rank));
        }
        let stop = start + width as i64;
        while let Some(Reverse(rank)) = self.queue.pop() {
            let node = self.nodes[rank];
            let old = self.memory[rank];
            for tick in start..stop {
                let mut result = [NULL; 2];
                if node.op == 1 {
                    result[0] = node.config;
                } else if node.op == 18 {
                    let reading = tick - DELAY;
                    let (stamp, value) =
                        self.radio_at(node.config, reading.rem_euclid(RING as i64) as usize);
                    if stamp == reading {
                        result[0] = value;
                    }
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
            let slots = self.memory[rank];
            let mixed = slots.iter().any(|&v| v != slots[0]);
            let changed = slots != old;
            if mixed {
                self.flag(rank);
            }
            if mixed || changed {
                for j in 0..self.readers[rank].len() {
                    let reader = self.readers[rank][j];
                    if mixed || reader <= rank {
                        self.flag(reader);
                    }
                    if changed && reader > rank && self.queued[reader] != self.generation {
                        self.queued[reader] = self.generation;
                        self.queue.push(Reverse(reader));
                    }
                }
            }
        }
        self.last_width = width;
        for &(rank, channel) in &self.transmitters {
            let history = self.radio.entry(channel).or_insert([ABSENT; RING]);
            for tick in start..stop {
                let slot = tick as usize % RING;
                let value = self.memory[rank][tick as usize % WIDTH][0];
                let (stamp, prior) = history[slot];
                history[slot] = (
                    tick,
                    if stamp == tick {
                        merge(prior, value)
                    } else {
                        value
                    },
                );
            }
        }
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
    let cycle: usize = pattern.iter().map(|&width| width as usize).sum();
    let mut spent = 0;
    let mut phase = 0;
    while spent < request.ticks {
        // 只跳过完整批长循环，末尾仍执行真实批次，以保存逆序读所用的上一批宽度。
        if (request.trace == 0 || (request.trace == 2 && spent > 0))
            && engine.pending.is_empty()
            && engine.receivers.is_empty()
            && engine.transmitters.is_empty()
            && radio.is_empty()
        {
            spent += (request.ticks - spent - 1) / cycle * cycle;
        }
        let width = usize::from(pattern[phase]).min(request.ticks - spent);
        let start = request.start + spent as i64;
        for entry in radio.chunks_exact(2) {
            for tick in start..start + width as i64 {
                engine.send(entry[0], tick as usize % RING, (tick, entry[1]));
            }
        }
        if let Err(config) = engine.batch(start, width) {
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
    if request.trace == 0 {
        engine.read(points, request.start + request.ticks as i64 - 1, output);
    } else if request.trace == 2 {
        unsafe { *request.change_count = changed };
    }
    0
}
