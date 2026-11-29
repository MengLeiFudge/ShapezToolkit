"""有线 S 枚举的保晶下界与四列计数上界。"""

from ..circuit import Literal
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq, _gate, _model, _rotate
from .ported_join import join_components
from .ported_kg_support import _CRYSTAL, _EMPTY, _PIN, _occupied, _place
from .ported_layout import Notch
from .ported_s_readout import _RULES, _WORDS

_ONE = _WORDS[0]
_TWO = Literal(_RULES.parse('Cu--Cu--'))
_LANES = (
    ((4, 0), (8, 1), (11, 2), (13, 0)),
    ((4, 2), (7, 1), (10, 0), (13, 2)),
    ((4, 0), (7, 0), (10, 0), (13, 0)),
    ((4, 2), (5, 1), (10, 2), (11, 0)),
)
_SIDE = {'row': (8, 0), 'below': (9, 0), 'even': (8, 1), 'odd': (9, 1), 'anchor': (10, 1)}
_PROFILES = {
    4: ((2, 3, 0), (2, 3, 0), (3, 0, 0), (3, 0, 0)),
    3: ((2, 3, 0), (2, 0, 3), (2, 3, 0), (3, 0, 0)),
    0: ((3, 0, 0), (3, 0, 0), (3, 0, 0), (2, 3, 0)),
}


def _tile(q, top, ground):
    rows = ('row',) if ground else ('row', 'below')
    neighbors = ('even', 'anchor') + (('odd',) if q >= 2 else ()) if q and not ground else ()
    incoming = ('unsupported',) if not ground and q < 3 else ()
    saved = () if top else ('forced', 'tally')

    def calculate(c, p):
        n = CornerProgram(c)
        part = c.add('VirtualAnalyzer', p['row'])
        occupied = _occupied(c, part)
        crystal = _eq(c, part, _CRYSTAL)
        kept = crystal if top else n.or_(crystal, p['forced'])
        out = {name: _rotate(c, p[name], 1) for name in rows} if q < 3 else {}
        if not ground:
            pin = _eq(c, part, _PIN)
            under = _occupied(c, c.add('VirtualAnalyzer', p['below']))
            ordinary = n.and_(occupied, n.not_(n.or_(pin, kept)))
            anchored = n.and_(ordinary, under)
            anchor = n.or_(anchored, p['anchor']) if q else anchored
            even = n.or_(ordinary, p['even']) if q == 2 else p['even'] if q else ordinary
            odd = n.or_(ordinary, p['odd']) if q == 3 else p.get('odd', ordinary)
            if q == 3:
                unsupported = n.not_(n.and_(anchor, n.and_(even, odd)))
            else:
                unsupported = p['unsupported']
                out.update(anchor=anchor, even=even)
                if q:
                    out['odd'] = odd
            if q:
                out['unsupported'] = unsupported
            floating = n.and_(n.not_(under), n.or_(pin, n.and_(ordinary, unsupported)))
            kept = n.or_(kept, floating)
            out['forced'] = kept

        # q0 记原列格数，q2 记保留格数。形状信号只载两份互不接触的计数标记。
        both = _gate(c, 'If', _TWO, n.and_(occupied, kept))
        one = _gate(c, 'If', _ONE, n.and_(occupied, n.not_(kept)))
        c.aliases.append((both, one))
        if top:
            out['tally'] = one
        else:
            old = p['tally']
            taller = c.add('VirtualStacker', old, one)
            unchanged = _gate(c, 'If', old, _eq(c, one, _EMPTY))
            stacked = _gate(c, 'If', taller, one)
            first = _gate(c, 'If', one, _eq(c, old, _EMPTY))
            c.aliases.append((unchanged, stacked, first))
            out['tally'] = unchanged
        return out
    return _model(rows + neighbors + incoming + saved, calculate)


def _limit():
    def decode(c, p):
        def digit(word):
            branches = tuple(_gate(c, 'If', Literal(i), _eq(c, word, value))
                             for i, value in enumerate((_EMPTY, *_WORDS)))
            c.aliases.append(branches)
            return branches[0]

        word, bound = p['tally'], p['bound']
        total = digit(c.add('VirtualHalfCutter', word))
        lower = digit(c.add('VirtualHalfCutter', _rotate(c, word, 2)))

        def lt(a, b):
            return c.add('LogicGateCompare', a, b, config='BA==')

        n = CornerProgram(c)
        upper = _choose(c, lt(bound, total), bound, total)
        valid = n.and_(n.not_(lt(bound, Literal(0))), n.and_(lt(bound, Literal(6)), n.not_(lt(upper, lower))))
        return {'lower': lower, 'upper': upper, 'status': _gate(c, 'If', _eq(c, lower, Literal(0)), valid)}
    return _model(('tally', 'bound'), decode)


def _cell(q, z):
    model = _tile(q, z == 4, z == 0)
    stride, front, lane = _PROFILES[z][q]
    focused = (q < 2 if z == 4 else q < 3 if z == 3 else q == 3)
    model.lane_nets = tuple(model.outputs[n] for n in ('forced', 'tally') if n in model.outputs) if focused else ()

    def pad(name, side):
        if name == 'unsupported':
            return Notch(37 if side == 'N' else 2, 11, 2, 'E' if side == 'N' else 'W')
        if name in _SIDE:
            return _SIDE[name]
        x, level = (8, 0) if name == 'forced' else (9, 1)
        return Notch(x + (20 if q == 2 else 0), 2 if side == 'N' else 17, level, side)

    return _place(model, {n: pad(n, 'N') for n in model.inputs}, {n: pad(n, 'S') for n in model.outputs},
                  width=1 if q == 3 and z == 0 else 2, lanes=_LANES[lane], stride=stride, front=front,
                  aligned=False, budget=650)


def _cap(q):
    model = _limit()
    model.lane_nets = tuple(model.outputs.values())
    inputs = {'tally': Notch(29 if q == 2 else 9, 2, 1, 'N'), 'bound': Notch(8, 17, 0, 'S')}
    outputs = {n: Notch(28 + i, 17, 0, 'S') for i, n in enumerate(model.outputs)}
    return _place(model, inputs, outputs, width=2, lanes=_LANES[2],
                  stride=3 if q == 2 else 4, front=0 if q == 2 else 2, aligned=False, budget=700)


def build_bounds():
    """输入五行原色及其下一层，按列输出计数范围和下界状态。"""
    templates = {(q, z): _cell(q, z) for q in range(4) for z in (4, 3, 0)}
    parts, links = {}, []
    for z in reversed(range(5)):
        for q in range(4):
            name = f'z{z}q{q}'
            template = templates[q, 3 if 1 <= z <= 3 else z]
            parts[name] = (*template, (2 * q, 4 - z))
            if q:
                prev = f'z{z}q{q-1}'
                links.extend((prev, n, name, n) for n in _SIDE if n in template[1]['inputs'])
                if z:
                    links.append((name, 'unsupported', prev, 'unsupported'))
            if z < 4:
                links.extend((f'z{z+1}q{q}', n, name, n) for n in ('forced', 'tally'))
            if z == 0:
                cap = f'cap{q}'
                parts[cap] = (*_cap(q), (2 * q, 5))
                links.append((name, 'tally', cap, 'tally'))
    bp, report = join_components(parts, links)
    report['inputs'] = {f'row{z}': report['inputs'][f'z{z}q0_row'] for z in range(5)} | {
        f'below{z}': report['inputs'][f'z{z}q0_below'] for z in range(1, 5)
    } | {f'bound{q}': report['inputs'][f'cap{q}_bound'] for q in range(4)}
    report['outputs'] = {f'{n}{q}': report['outputs'][f'cap{q}_{n}']
                         for q in range(4) for n in ('lower', 'upper', 'status')}
    return bp, report
