"""按 Shapez 2 1.2.0-rc3 的信号批更新规则回放原生接线。"""

from base64 import b64decode
from collections import defaultdict
from functools import cache
from graphlib import CycleError, TopologicalSorter
from heapq import heapify, heappop, heappush
from random import Random

from ...mari.blueprint import Wiring, _kind
from ...mari.ports import OPERATIONS, PORTS
from ...mari.signals import Signal, decode_constant, merge, operate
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

    def __init__(self, blueprint, report, *, seed=0, adversarial=False, feedback_cuts=(), feedback_cut_min_nodes=512):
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
                config = decode_constant(entry['C'])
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
        self.last_start = dict.fromkeys(self.nodes, -2 * _BATCH_MAX)
        self.radio = defaultdict(dict)
        self.tick = 0
        self._has_radios = any(kind.startswith('radio_') for kind, *_ in self.nodes.values())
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
        if self.feedback_components or self._has_radios:
            raise ValueError('仅纯组合有线图可计算前馈深度')
        depths = {}
        for node in self.order:
            depths[node] = 1 + max((depths[parent] for parent in self.dependencies[node]), default=0)
        return max((depths.get(node, 0) for node in self.outputs.values()), default=0)

    def batch(self, width, values):
        if not 1 <= width <= _BATCH_MAX or values.keys() != self.inputs.keys():
            raise ValueError('每批需有 1～4 个信号刻和全部公开输入')
        start = self.tick
        stop = start + width
        external = {i: values[name] for name, i in self.inputs.items()}
        if self._has_radios:
            self._radio_batch(start, stop, external)
        else:
            self._wired_batch(start, stop, external)
        self.tick = stop
        return [{name: external[idx] if idx in external else self.memory[idx][tick % _BATCH_MAX][0]
                 for name, idx in self.outputs.items()} for tick in range(start, stop)]

    def _wired_batch(self, start, stop, external):
        # 四个缓冲槽都没变化时，读者的结果与批长、槽位和更新顺序无关。
        queued = self._pending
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
                else:
                    def read(src, port):
                        if src in external:
                            return external[src]
                        age = 0 if self._rank[src] < rank else self._last_width
                        return None if age > _BATCH_MAX else memory[src][(tick - age) % _BATCH_MAX][port]

                    signals = tuple(merge(read(src, port) for src, port in arg) for arg in args)
                    result = signals if op == 'merge' else operate(op, signals, config if isinstance(config, int) else 0)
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

    def _radio_batch(self, start, stop, external):
        memory, previous = self.memory, self.last_start
        # SignalBuffer 的逆序读取用两批起始刻之差修正槽位。
        for i in self.order:
            op, args, config, _ = self.nodes[i]
            slots = memory[i]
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
                        age = start - previous[src]
                        return None if age > _BATCH_MAX else memory[src][(tick - age) % _BATCH_MAX][port]

                    signals = tuple(merge(read(src, port) for src, port in arg) for arg in args)
                    if op == 'radio_tx':
                        radio = self.radio[config]
                        address = tick % (2 * _RADIO_DELAY)
                        stamp, value = radio.get(address, (-1, None))
                        radio[address] = (tick, merge((value, signals[0])) if stamp == tick else signals[0])
                        continue
                    result = signals if op == 'merge' else operate(op, signals, config if isinstance(config, int) else 0)
                slots[tick % _BATCH_MAX] = result
            previous[i] = start
