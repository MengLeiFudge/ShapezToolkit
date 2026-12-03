"""对已穷尽的双尾针域求最小精确掩码识别式。"""

from functools import cache

_WIDTH = 40
_MASK = (1 << _WIDTH) - 1


def _rotate(columns):
    return min(columns[i:] + columns[:i] for i in range(4))


def _encode(columns):
    return sum(word << (10 * q) for q, word in enumerate(columns))


def _prime_cubes(points):
    """从全部正点穷尽合并，每个立方体的所有赋值都须在正点中。"""
    active = {(value, _MASK) for value in points}
    primes = set()
    while active:
        combined = set()
        used = set()
        for value, mask in active:
            bits = value
            while bits:
                bit = bits & -bits
                bits ^= bit
                neighbor = value ^ bit, mask
                if neighbor in active:
                    combined.add((value ^ bit, mask ^ bit))
                    used.update(((value, mask), neighbor))
        primes.update(active - used)
        active = combined
    return sorted(primes)


def _cover(points):
    cubes = _prime_cubes(points)
    ordered = sorted(points)
    coverage = [sum(1 << i for i, point in enumerate(ordered) if point & mask == value)
                for value, mask in cubes]
    options = [tuple(j for j, covered in enumerate(coverage) if covered & (1 << i))
               for i in range(len(ordered))]
    order = sorted(range(len(ordered)), key=lambda i: len(options[i]))

    @cache
    def optimum(left):
        if not left:
            return 0, 0, ()
        pivot = next(i for i in order if left & (1 << i))
        best = None
        for j in options[pivot]:
            count, literals, choices = optimum(left & ~coverage[j])
            candidate = count + 1, literals + cubes[j][1].bit_count(), (j, *choices)
            if best is None or candidate < best:
                best = candidate
        assert best is not None
        return best

    count, literals, choices = optimum((1 << len(points)) - 1)
    selected = [cubes[j] for j in sorted(choices)]
    expanded = set()
    for value, mask in selected:
        free = _MASK ^ mask
        bits = free
        while True:
            expanded.add(value | bits)
            if bits == 0:
                break
            bits = (bits - 1) & free
    if expanded != points:
        raise AssertionError('双针识别式未准确覆盖有限域')
    return {'points': len(points), 'rows': count, 'literal_bits': literals, 'prime_cubes': len(cubes),
            'covers': selected}


def recognize_double(targets):
    """先归一目标，再根据最少掩码数和最少固定比特数精确优化。"""
    points = set(targets)
    result = {'C4': _cover({_encode(point) for point in points})}
    if all(_rotate(point[::-1]) in points for point in points):
        mirrored = {min(point, _rotate(point[::-1])) for point in points}
        result['D4'] = _cover({_encode(point) for point in mirrored})
    return result
