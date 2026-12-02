"""按 Shapez 2 1.2.0-rc3 的信号批更新规则回放原生接线。"""

from base64 import b64decode
from collections import defaultdict
from functools import cache
from graphlib import CycleError, TopologicalSorter
from heapq import heapify, heappop, heappush
from random import Random

from ...mari.blueprint import Wiring, _kind
from ...mari.ports import OPERATIONS, PORTS
from ...mari.shapes import MAX_LAYERS, Shape
from ...mari.signals import Signal, decode_constant, merge, operate
from ._native_batch import NativeReplay, RadioHistories, configured_replay
from ._signal_graph import strong_components
from .ported_assembly import _index

_BATCH_MAX = 4
_RADIO_DELAY = 3 * _BATCH_MAX
_Node = tuple[str, tuple[tuple[tuple[int, int], ...], ...], Signal, int]


class _OrderBudgetExceeded(ValueError):
    pass


def _minimum_forward_order(group, dependencies, budget=100_000, *, graph_budget=None):
    """对稀疏大环用边不相交的环作下界，精确搜索需要留下的顺序边。"""
    members = set(group)
    internal = {n: (dependencies[n] & members) - {n} for n in group}
    best = None
    visited = set()
    graph_visits = 0

    def order_or_cycle(removed):
        nonlocal graph_visits
        graph_visits += len(group)
        if graph_budget is not None and graph_visits > graph_budget:
            raise _OrderBudgetExceeded('反馈环的精确逆序排列超出图遍历预算')
        graph = {n: tuple(p for p in sorted(parents) if (n, p) not in removed)
                 for n, parents in internal.items()}
        try:
            return tuple(reversed(tuple(TopologicalSorter(graph).static_order()))), ()
        except CycleError as error:
            cycle = error.args[1]
            return (), tuple((n, p) for p, n in zip(cycle, cycle[1:]))

    def search(removed):
        nonlocal best
        if removed in visited or (best is not None and len(removed) >= best[0]):
            return
        visited.add(removed)
        if len(visited) > budget:
            raise _OrderBudgetExceeded('反馈环的精确逆序排列超出搜索预算')
        order, cycle = order_or_cycle(removed)
        if order:
            best = len(removed), order
            return
        if best is not None:
            disjoint = set(removed) | set(cycle)
            lower = len(removed) + 1
            while lower < best[0]:
                _, next_cycle = order_or_cycle(disjoint)
                if not next_cycle:
                    break
                lower += 1
                disjoint.update(next_cycle)
            if lower >= best[0]:
                return
        for edge in sorted(cycle, key=lambda pair: (-len(internal[pair[0]]), pair)):
            search(removed | {edge})

    search(frozenset())
    assert best is not None
    return best[1]


def _most_backward(group, dependencies):
    """选最长逆序的排列。逐项假定哪一个节点最后更新，记忆化求精确值。"""
    if len(group) == 1:
        return group
    if len(group) > 16:
        return _minimum_forward_order(group, dependencies)
    readers = [sum(1 << j for j, target in enumerate(group) if node in dependencies[target]) for node in group]

    @cache
    def best(mask):
        if not mask:
            return 0, ()
        candidates = []
        for i, node in enumerate(group):
            bit = 1 << i
            if mask & bit:
                prior = mask ^ bit
                score, order = best(prior)
                candidates.append((score + (prior & readers[i]).bit_count(), (*order, node)))
        return max(candidates)

    return best((1 << len(group)) - 1)[1]


def _reverse_across_registers(group, dependencies, registers):
    """仅为排列切断寄存器出口，局部环仍使用原来的精确逆序。"""
    members = set(group)
    reduced = {node: (dependencies[node] & members) - registers for node in sorted(group)}
    groups = strong_components(reduced)
    membership = {node: i for i, component in enumerate(groups) for node in component}
    graph = {i: sorted({membership[p] for n in component for p in reduced[n] if membership[p] != i})
             for i, component in enumerate(groups)}
    return tuple(node for i in reversed(tuple(TopologicalSorter(graph).static_order()))
                 for node in _most_backward(groups[i], reduced))


class BatchReplay:
    """每批推进 1～4 信号刻，支持原生飞线、本地缓冲和无线历史。"""

    def __init__(self, blueprint, report, *, seed=0, adversarial=False, feedback_cuts=(), feedback_cut_min_nodes=512,
                 quadrants=4, max_layers=MAX_LAYERS):
        if not isinstance(quadrants, int) or quadrants < 2 or quadrants % 2:
            raise ValueError('回放需要正偶数个象限')
        if not isinstance(max_layers, int) or max_layers < 1:
            raise ValueError('回放层数必须为正整数')
        self._quadrants, self._max_layers = quadrants, max_layers
        self._native = None
        self._native_api = configured_replay()
        wiring = Wiring(blueprint['BP'])
        self.inputs = {name: _index(wiring, i, p) for name, (i, p) in report['inputs'].items()}
        outputs = {**report['outputs'], **report.get('observe', {})}
        paired = {sender: receiver for receiver, sender in wiring.short_ports.items()}
        offset = len(wiring.entries)

        def output_index(index):
            wires = wiring.pins[index][2]
            if wires:
                roots = {wiring._find(pin) for pin in wires}
                if len(roots) != 1:
                    raise ValueError(f'观察点 {wiring.sites[index]} 跨多条导线网')
                return offset + roots.pop()
            return paired.get(index, index)

        self.outputs = {name: output_index(_index(wiring, i, p)) for name, (i, p) in outputs.items()}
        external = set(self.inputs.values())
        networks = {wiring._find(pin) for pins in wiring.pins.values() for pin in pins[2]}
        self.nodes: dict[int, _Node] = {offset + net: ('merge', (tuple(wiring.drivers[net]),), 0, 1)
                      for net in networks if wiring.drivers[net]}
        shorts = set(wiring.short_ports)

        def arguments(index):
            roots = (wiring._find(pin) for pin in wiring.pins[index][1])
            return tuple(((offset + net, 0),) if offset + net in self.nodes else tuple(wiring.drivers[net])
                         for net in roots)

        for index, (_, entry) in enumerate(wiring.entries):
            if index in external or wiring.pins[index][2] or index in paired:
                continue
            kind = _kind(entry)
            config = 0
            args = arguments(index)
            if kind == 'ConstantSignal':
                config = decode_constant(entry['C'], quadrants=quadrants, max_layers=max_layers)
                op = 'literal'
            elif kind == 'WireTransmitterReceiver':
                if index not in shorts:
                    raise ValueError(f'原生回放发现未声明的接收口 {wiring.sites[index]}')
                # 飞线一对端点由 SignalPortSystem 建成同一个模拟节点。
                args = arguments(wiring.short_ports[index])
                op = 'merge'
            elif kind == 'WireTransmitterSender':
                op = 'merge'
            elif kind in ('ControlledSignalReceiver', 'ControlledSignalTransmitter'):
                ((source, _),) = wiring._direct_sources(index, 0)
                config = decode_constant(wiring.entries[source][1]['C'])
                if not isinstance(config, int):
                    raise ValueError(f'无线频道不是整数 {wiring.sites[index]}')
                op = 'radio_rx' if kind.endswith('Receiver') else 'radio_tx'
                args = args[1:] if op == 'radio_tx' else ()
            else:
                op = OPERATIONS[kind]
                if kind == 'LogicGateCompare':
                    config = int.from_bytes(b64decode(entry['C']), 'little')
            self.nodes[index] = op, args, config, len(PORTS[kind][0]) or 1
        self.dependencies = {i: {j for arg in args for j, _ in arg if j not in external}
                             for i, (_, args, _, _) in self.nodes.items()}
        groups = strong_components(self.dependencies)
        membership = {node: i for i, group in enumerate(groups) for node in group}
        between = {i: {membership[p] for n in group for p in self.dependencies[n] if membership[p] != i}
                   for i, group in enumerate(groups)}
        order = []
        self.order_fallback_sizes = []
        registers = {self.outputs[name] for name in feedback_cuts}
        rng = Random(seed)
        for i in TopologicalSorter(between).static_order():
            group = groups[i]
            if not adversarial:
                order.extend(rng.sample(group, len(group)))
                continue
            cuts = registers.intersection(group) if len(group) > max(16, feedback_cut_min_nodes) else set()
            if not cuts:
                order.extend(_most_backward(group, self.dependencies))
                continue
            try:
                # 大组合环的一次尝试可能遍历全图多次，另计遍历节点开销。
                order.extend(_minimum_forward_order(group, self.dependencies, graph_budget=3_200_000))
            except _OrderBudgetExceeded:
                order.extend(_reverse_across_registers(group, self.dependencies, cuts))
                self.order_fallback_sizes.append(len(group))
        self.order = tuple(order)
        self.feedback_components = tuple(group for group in groups if len(group) > 1 or group[0] in self.dependencies[group[0]])
        feedback_ports = shorts.intersection(n for group in self.feedback_components for n in group)
        self.feedback_flywires = len(feedback_ports)
        self.local_feedback_flywires = sum(wiring.sites[n][0] == wiring.sites[wiring.short_ports[n]][0]
                                           for n in feedback_ports)
        rank = {node: i for i, node in enumerate(self.order)}
        self.backward_edges = sum(rank[p] >= rank[i] for i, parents in self.dependencies.items() for p in parents)
        self.memory: dict[int, list[tuple[Signal, ...]]] = {i: [(None,) * spec[-1]] * _BATCH_MAX for i, spec in self.nodes.items()}
        self.radio = defaultdict(dict)
        self.tick = 0
        self._radio_rx = tuple(rank[i] for i, spec in self.nodes.items() if spec[0] == 'radio_rx')
        self._radio_tx = tuple((i, spec[2]) for i, spec in self.nodes.items() if spec[0] == 'radio_tx')
        self._rank = rank
        self._readers = defaultdict(list)
        for node in self.order:
            for arg in self.nodes[node][1]:
                for source, _ in arg:
                    self._readers[source].append(rank[node])
        self._pending = set(range(len(self.order)))
        self._external = {}
        self._last_width = 2 * _BATCH_MAX

    def combinational_depth(self):
        """统计公开结果最长路径上的原生模拟节点，含导线网及转发节点。"""
        if self.feedback_components or self._radio_rx or self._radio_tx:
            raise ValueError('仅纯组合有线图可计算前馈深度')
        depths = {}
        for node in self.order:
            depths[node] = 1 + max((depths[parent] for parent in self.dependencies[node]), default=0)
        return max((depths.get(node, 0) for node in self.outputs.values()), default=0)

    @property
    def idle(self):
        """本地缓冲是否稳定。含无线端点时仍需计入在途无线信号。"""
        return self._native.idle() if self._native else not self._pending

    def batch(self, width, values):
        """按一次游戏批更新推进 1～4 刻，逐刻返回所有公开和观察信号。"""
        if not isinstance(width, int) or not 1 <= width <= _BATCH_MAX:
            raise ValueError('每批需有 1～4 个信号刻')
        return self.advance(width, values, pattern=(width,), trace=True)

    def _start_native(self):
        if isinstance(self.radio, RadioHistories):
            raise ValueError('原生回放已经开始')
        self._native = NativeReplay(self._native_api, self.nodes, self.order, self.inputs, self.outputs,
                                    self._quadrants, self._max_layers)
        for channel, events in self.radio.items():
            for slot, event in events.items():
                self._native.send(channel, slot, event)
        self.radio = RadioHistories(self._native)

    def periodic_clock(self, labels: tuple[str, ...], period: int):
        """为原生回放标记可验证的独立时钟输出和候选周期。"""
        if self._native is None and not self.tick and self._native_api:
            self._start_native()
        if self._native is None:
            raise ValueError('周期信号源需要原生回放')
        self._native.periodic_clock(labels, period)

    def checkpoint(self) -> bytes:
        """保存当前原生批边界，可在同一网表的新回放中继续。"""
        if self._native is None:
            raise ValueError('检查点需要已开始的原生回放')
        return self._native.checkpoint()

    def restore(self, data: bytes):
        """恢复原生延迟环及寄存状态，下一次 advance 从保存的时刻启动。"""
        if self.tick or self._native is not None or not self._native_api or self.radio:
            raise ValueError('检查点只能恢复到未开始的原生回放')
        native = NativeReplay(self._native_api, self.nodes, self.order, self.inputs, self.outputs,
                              self._quadrants, self._max_layers)
        self.tick = native.restore(data)
        self._native = native
        self.radio = RadioHistories(native)

    def advance(self, ticks, values, *, pattern=(4, 1, 4, 1), radio=None, trace=False, outputs=None):
        """保持输入推进多批，默认返回末刻。`trace='changes'` 记录起始值与变化偏移。"""
        if not isinstance(trace, bool) and trace != 'changes':
            raise ValueError('回放追踪需为布尔值或 changes')
        if not isinstance(ticks, int) or ticks < 1 or self.tick + ticks >= 1 << 63:
            raise ValueError('推进刻数超出范围')
        pattern = tuple(pattern)
        if not pattern or any(not isinstance(width, int) or not 1 <= width <= _BATCH_MAX for width in pattern):
            raise ValueError('批长必须为 1～4 刻')
        if values.keys() != self.inputs.keys():
            raise ValueError('回放需要全部公开输入')
        radio = {} if radio is None else radio
        labels = tuple(self.outputs if outputs is None else outputs)
        for value in (*values.values(), *radio.values()):
            if isinstance(value, Shape) and (not 1 <= len(value.layers) <= self._max_layers
                                             or any(len(row) != self._quadrants for row in value.layers)):
                raise ValueError('回放信号的图形尺寸与网表不一致')
        if self.tick == 0 and self._native is None and self._native_api:
            self._start_native()
        if self._native:
            result = self._native.run(self.tick, ticks, pattern, values, labels, radio, trace)
            self.tick += ticks
            return result
        return self._advance_python(ticks, values, pattern, radio, trace, labels)

    def _advance_python(self, ticks, values, pattern, radio, trace, labels):
        external = {i: values[name] for name, i in self.inputs.items()}
        points = [(name, self.outputs[name]) for name in labels]
        start = self.tick
        stop = start + ticks
        phase = 0
        cycle = sum(pattern)
        rows = []
        changes = trace == 'changes'
        wired = not (self._radio_rx or self._radio_tx or radio)
        unchanged = external == self._external

        def sample(tick):
            return {name: external[idx] if idx in external else self.memory[idx][tick % _BATCH_MAX][0]
                    for name, idx in points}

        while self.tick < stop:
            if wired and unchanged and self.idle and (not trace or changes and rows):
                self.tick += (stop - self.tick - 1) // cycle * cycle
            width = min(pattern[phase], stop - self.tick)
            end = self.tick + width
            for channel, value in radio.items():
                for tick in range(self.tick, end):
                    self.radio[channel][tick % (2 * _RADIO_DELAY)] = tick, value
            self._update_batch(self.tick, end, external)
            if changes:
                for tick in range(self.tick, end):
                    values_at_tick = sample(tick)
                    if not rows or rows[-1][1] != values_at_tick:
                        rows.append((tick - start, values_at_tick))
            elif trace:
                rows.extend(sample(tick) for tick in range(self.tick, end))
            self.tick = end
            unchanged = True
            phase = (phase + 1) % len(pattern)
        return rows if trace else sample(stop - 1)

    def _update_batch(self, start, stop, external):
        # 四个缓冲槽都没变化时，读者的结果与批长、槽位和更新顺序无关。
        queued = self._pending
        queued.update(self._radio_rx)
        for source, value in external.items():
            if value != self._external.get(source):
                queued.update(self._readers[source])
        heap = list(queued)
        heapify(heap)
        self._pending = set()
        self._external = external
        memory = self.memory
        while heap:
            rank = heappop(heap)
            node = self.order[rank]
            op, args, config, _ = self.nodes[node]
            slots = memory[node]
            old = slots.copy()
            for tick in range(start, stop):
                if op == 'literal':
                    result = (config,)
                elif op == 'radio_rx':
                    reading = tick - _RADIO_DELAY
                    stamp, value = self.radio[config].get(reading % (2 * _RADIO_DELAY), (-1, None))
                    result = (value if stamp == reading else None,)
                else:
                    def read(src, port):
                        if src in external:
                            return external[src]
                        age = 0 if self._rank[src] < rank else self._last_width
                        return None if age > _BATCH_MAX else memory[src][(tick - age) % _BATCH_MAX][port]

                    signals = tuple(merge(read(src, port) for src, port in arg) for arg in args)
                    result = signals if op in ('merge', 'radio_tx') else operate(
                        op, signals, config if isinstance(config, int) else 0, max_layers=self._max_layers)
                slots[tick % _BATCH_MAX] = result
            changed = slots != old
            if slots.count(slots[0]) != _BATCH_MAX:
                self._pending.add(rank)
                self._pending.update(self._readers[node])
            if changed:
                for reader in self._readers[node]:
                    if reader <= rank:
                        self._pending.add(reader)
                    elif reader not in queued:
                        queued.add(reader)
                        heappush(heap, reader)
        self._last_width = stop - start
        # 无线延迟长于一批，可以在所有接收端读完旧值后统一发布。
        for node, channel in self._radio_tx:
            radio = self.radio[channel]
            for tick in range(start, stop):
                address = tick % (2 * _RADIO_DELAY)
                stamp, value = radio.get(address, (-1, None))
                signal = memory[node][tick % _BATCH_MAX][0]
                radio[address] = (tick, merge((value, signal)) if stamp == tick else signal)
