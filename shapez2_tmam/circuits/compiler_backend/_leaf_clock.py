"""对齐三组叶端寄存器的四根时钟线。"""

from .ported_floor_wires import orient
from .ported_join import join_components
from .ported_layout import Notch
from .ported_pin_enum import _place


def build_clock_strip(clock, registers, clocks):
    pads = {key: (8 + i // 2, i % 2) for i, key in enumerate(clocks)}
    ports = {key: (8 + i % 4, i // 4) for i, key in enumerate(clock.inputs)}
    parts = {}
    output = pads | {'active': Notch(10, 17, 0, 'S')}
    for width in (1, 2):
        try:
            tile = _place(clock, width=width, inputs=ports, outputs=output, front=2, stride=1, separate=False)
        except ValueError as error:
            failure = error
        else:
            parts['clock'] = (*orient(tile), (0, 0))
            break
    else:
        raise ValueError('时钟板无法对齐母线') from failure

    x, previous, links = width, 'clock', []
    for index, (model, names) in enumerate(registers):
        name = f'store_{index}'
        inputs = pads | {f'next_{field}': Notch(8 + i, 2, 1, 'N') for i, field in enumerate(names)}
        outputs: dict[str, Notch | tuple[int, int]] = {
            field: Notch(8 + i, 17, 0, 'S') for i, field in enumerate(model.outputs)
        }
        if index + 1 < len(registers):
            for key, pos in pads.items():
                model.outputs[key] = model.inputs[key]
                outputs[key] = pos
        for width in (1, 2, 3):
            try:
                bp, report = orient(_place(model, width=width, inputs=inputs, outputs=outputs, control=True,
                                           aligned=True, separate=False, front=3, stride=1))
            except ValueError as error:
                failure = error
            else:
                report['observe'] = {key: report['outputs'][key] for key in names}
                parts[name] = bp, report, (x, 0)
                break
        else:
            raise ValueError(f'{name} 无法对齐时钟母线') from failure
        x += width
        links.extend((previous, key, name, key) for key in clocks)
        previous = name
    bp, report = join_components(parts, links)
    for side in ('inputs', 'outputs', 'observe'):
        report[side] = {key[6:] if key.startswith('clock_') else key[8:]: port for key, port in report[side].items()}
    return bp, report
