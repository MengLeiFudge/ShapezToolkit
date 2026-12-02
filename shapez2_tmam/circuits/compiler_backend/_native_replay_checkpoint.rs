//! 原生批边界检查点，保留延迟环、寄存槽和待更新队列。

use super::{ABSENT, Broadcast, Engine, RING, RadioLane, Signal, WIDTH};
use std::collections::HashMap;
use std::slice;

const MAGIC: &[u8; 8] = b"SHZRCK01";

fn put_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put_i64(out: &mut Vec<u8>, value: i64) {
    out.extend_from_slice(&value.to_le_bytes());
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, len: usize) -> Option<&'a [u8]> {
        let (value, tail) = self.0.split_at_checked(len)?;
        self.0 = tail;
        Some(value)
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }

    fn flag(&mut self) -> Option<bool> {
        match self.take(1)?[0] {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

fn encode(engine: &Engine) -> Option<Vec<u8>> {
    let end = engine.radio_end?;
    if !engine.queue.is_empty() || end <= 0 {
        return None;
    }
    let mut out = MAGIC.to_vec();
    put_i64(&mut out, end);
    for count in [
        engine.nodes.len(),
        engine.external.len(),
        engine.last_width,
        engine.values.len(),
    ] {
        put_u32(&mut out, count.try_into().ok()?);
    }
    for value in &engine.values {
        let bytes = value.encode();
        put_u32(&mut out, bytes.len().try_into().ok()?);
        out.extend_from_slice(&bytes);
    }
    for &value in engine
        .external
        .iter()
        .chain(engine.memory.iter().flatten().flatten())
    {
        put_u32(&mut out, value);
    }
    put_u32(&mut out, engine.pending.len().try_into().ok()?);
    for &rank in &engine.pending {
        put_u32(&mut out, rank.try_into().ok()?);
    }
    let mut channels: Vec<_> = engine.radio_slots.iter().collect();
    channels.sort_unstable_by_key(|&(channel, _)| *channel);
    put_u32(&mut out, channels.len().try_into().ok()?);
    for (&channel, &slot) in channels {
        let lane = &engine.radio[slot];
        put_u32(&mut out, channel);
        put_u32(&mut out, lane.input.unwrap_or(u32::MAX));
        out.extend([u8::from(lane.manual), u8::from(lane.dirty)]);
        put_i64(&mut out, lane.watch_from);
        put_i64(&mut out, lane.watch_until);
        put_i64(&mut out, lane.live.map_or(i64::MIN, |live| live.start));
        put_u32(&mut out, lane.live.map_or(0, |live| live.value));
        for &(stamp, value) in &lane.events {
            put_i64(&mut out, stamp);
            put_u32(&mut out, value);
        }
    }
    Some(out)
}

fn decode(engine: &mut Engine, data: &[u8]) -> Option<i64> {
    let mut reader = Reader(data);
    if reader.take(MAGIC.len())? != MAGIC || engine.radio_end.is_some() {
        return None;
    }
    let end = reader.i64()?;
    let nodes = reader.u32()? as usize;
    let inputs = reader.u32()? as usize;
    let last_width = reader.u32()? as usize;
    let value_count = reader.u32()? as usize;
    if end <= 0
        || nodes != engine.nodes.len()
        || inputs != engine.external.len()
        || !(1..=WIDTH).contains(&last_width)
        || value_count > reader.0.len() / 5
    {
        return None;
    }
    let mut values = Vec::new();
    let mut ids = HashMap::new();
    for index in 0..value_count {
        let len = reader.u32()? as usize;
        let bytes = reader.take(len)?;
        match bytes.first()? {
            b'n' | b'!' if len == 1 => (),
            b'i' if len >= 2 => (),
            b'c' if len == 2 => (),
            b's' if len > 1 && len % 2 == 1 => (),
            _ => return None,
        }
        let value = Signal::parse(bytes);
        if ids.insert(value.clone(), index as u32).is_some() {
            return None;
        }
        values.push(value);
    }
    if !values.starts_with(&engine.values) {
        return None;
    }
    let signal =
        |reader: &mut Reader<'_>| reader.u32().filter(|&value| (value as usize) < value_count);
    let external = (0..inputs)
        .map(|_| signal(&mut reader))
        .collect::<Option<Vec<_>>>()?;
    let mut memory = vec![[[0; 2]; WIDTH]; nodes];
    for port in memory.iter_mut().flatten().flatten() {
        *port = signal(&mut reader)?;
    }
    let count = reader.u32()? as usize;
    if count > nodes {
        return None;
    }
    let mut flagged = vec![false; nodes];
    let mut pending = Vec::with_capacity(count);
    for _ in 0..count {
        let rank = reader.u32()? as usize;
        if std::mem::replace(flagged.get_mut(rank)?, true) {
            return None;
        }
        pending.push(rank);
    }
    let mut seen = std::collections::HashSet::new();
    let mut lanes = Vec::new();
    for _ in 0..reader.u32()? {
        let channel = reader.u32()?;
        if !seen.insert(channel) {
            return None;
        }
        let mut lane = RadioLane::new();
        lane.input = match reader.u32()? {
            u32::MAX => None,
            id if (id as usize) < value_count => Some(id),
            _ => return None,
        };
        lane.manual = reader.flag()?;
        lane.dirty = reader.flag()?;
        lane.watch_from = reader.i64()?;
        lane.watch_until = reader.i64()?;
        let start = reader.i64()?;
        let value = signal(&mut reader)?;
        lane.live = if start == i64::MIN {
            None
        } else if start < end {
            Some(Broadcast { start, value })
        } else {
            return None;
        };
        let mut events = [ABSENT; RING];
        for event in &mut events {
            *event = (reader.i64()?, signal(&mut reader)?);
        }
        lane.events = events;
        lanes.push((channel, lane));
    }
    if !reader.0.is_empty()
        || !engine
            .radio_slots
            .keys()
            .all(|channel| seen.contains(channel))
    {
        return None;
    }
    engine.broadcasts.clear();
    engine.radio_watch.clear();
    engine.manual_lanes.clear();
    engine.radio_inputs.clear();
    for (channel, mut lane) in lanes {
        let slot = engine.radio_slot(channel);
        std::mem::swap(&mut lane.tx, &mut engine.radio[slot].tx);
        std::mem::swap(&mut lane.rx, &mut engine.radio[slot].rx);
        if lane.manual {
            engine.manual_lanes.push(slot);
        }
        if lane.dirty {
            engine.broadcasts.push(slot);
        }
        if lane.watch_from != i64::MAX {
            engine.radio_watch.push(slot);
        }
        if let Some(value) = lane.input {
            engine.radio_inputs.push((slot, value));
        }
        engine.radio[slot] = lane;
    }
    engine.external = external;
    engine.values = values;
    engine.ids = ids;
    engine.memory = memory;
    engine.pending = pending;
    engine.flagged = flagged;
    engine.last_width = last_width;
    engine.radio_end = Some(end);
    Some(end)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_checkpoint(
    engine: &Engine,
    output: *mut u8,
    capacity: usize,
) -> usize {
    let Some(data) = encode(engine) else { return 0 };
    if !output.is_null() && capacity >= data.len() {
        unsafe { std::ptr::copy_nonoverlapping(data.as_ptr(), output, data.len()) };
    }
    data.len()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shapez_replay_restore(
    engine: &mut Engine,
    data: *const u8,
    len: usize,
) -> i64 {
    if data.is_null() || len == 0 {
        return -1;
    }
    decode(engine, unsafe { slice::from_raw_parts(data, len) }).unwrap_or(-1)
}
