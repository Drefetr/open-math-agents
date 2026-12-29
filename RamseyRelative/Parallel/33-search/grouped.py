"""Exact grouped enumeration for the 920-label input, used by the verifier.

Every structural precondition and every bound used to skip a support is
checked on the supplied graph. The plain callback enumerates by individual
labels as in host.py. No search module or generation code is needed.
"""
from functools import cache
from itertools import combinations


PREFIX = (1 << 146) - 1


def _check(flag, message):
    if not flag:
        raise ValueError('group check ' + message)


def _bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x -= bit


@cache
def _large(quotient, k):
    """All k-sets by binary branching, using a greedy clique partition."""
    def visit(pool, need, chosen):
        if not need:
            yield chosen
            return
        if pool.bit_count() < need:
            return
        rest = pool
        for _ in range(need):
            if not rest:
                return
            clique = rest
            while clique:
                bit = clique & -clique
                rest ^= bit
                clique &= quotient[bit.bit_length()-1]
        i = max(_bits(pool), key=lambda v: (quotient[v] & pool).bit_count())
        bit = 1 << i
        yield from visit(pool & ~quotient[i] ^ bit, need-1, chosen | bit)
        yield from visit(pool ^ bit, need, chosen)
    return tuple(visit((1 << len(quotient))-1, k, 0))


@cache
def _validate(g, triangles, plain, boundary):
    _check(len(g) == 920 and all(0 <= x < (1 << 920) for x in g), 'graph order')
    _check(all(0 <= v < 146 for t in triangles for v in t), 'triangle in suffix')
    groups = []
    cursor = 146
    for i in range(72):
        short = i >= 36 and i % 9 < (5, 4, 5, 4)[(i//9) % 4]
        size = 10 if short else 11
        groups.append(((1 << size)-1) << cursor)
        cursor += size
    _check(cursor == len(g), 'partition')
    quotient, contact = [], []
    for i, group in enumerate(groups):
        row = g[next(_bits(group))]
        _check(all(g[v] == row for v in _bits(group)) and not row & group,
               'independent twins')
        _check(all(g[v] & group == (group if row >> v & 1 else 0)
                   for v in range(len(g))), 'incomplete join')
        quotient.append(sum(1 << j for j, h in enumerate(groups) if h & row))
        contact.append(row & PREFIX)
    quotient = tuple(quotient)
    _check(not _large(quotient, 19), 'support of size 19')
    active = (PREFIX & ~63) | boundary
    small = tuple(row & PREFIX for row in g[:146])
    _check(next(plain(small, triangles, active, 41), None) is None, 'prefix above 40')
    # At most 16 nonempty classes give at most 16*11 + 40 = 216.
    blocks = []
    for size in (17, 18):
        supports = _large(quotient, size)
        _check(len(supports) == (891 if size == 17 else 6), 'support count')
        for support in supports:
            prefix, suffix = active, 0
            for i in _bits(support):
                prefix &= ~contact[i]
                suffix |= groups[i]
            if size == 17:
                k = 218 - suffix.bit_count()
                _check(next(plain(small, triangles, prefix, k), None) is None,
                       'rank 218 on seventeen classes')
            else:
                blocks.append((prefix, suffix, tuple(groups[i] for i in _bits(support))))
    return small, blocks


def safe_sets(g, triangles, remaining, need, plain):
    """Exact on any remaining label set at ranks >=218 of a checked graph."""
    _check(need >= 218 and 0 <= remaining < 1 << len(g), 'domain')
    triangles = tuple(map(tuple, triangles))
    small, blocks = _validate(tuple(g), triangles, plain, remaining & 63)
    for prefix, suffix, groups in blocks:
        suffix &= remaining
        if any(not group & suffix for group in groups):
            continue
        prefix &= remaining
        minimum = max(0, need - suffix.bit_count())
        for k in range(minimum, min(40, need, prefix.bit_count())+1):
            found = tuple(plain(small, triangles, prefix, k))
            if not found:
                break
            for omitted in combinations(_bits(suffix), k + suffix.bit_count() - need):
                kept = suffix ^ sum(1 << v for v in omitted)
                if all(group & kept for group in groups):
                    for part in found:
                        yield part | kept
