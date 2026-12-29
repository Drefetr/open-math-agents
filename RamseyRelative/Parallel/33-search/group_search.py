"""Separate rank generator for the large host, using maximal supports."""
from functools import cache
from itertools import combinations


def _labels(mask):
    while mask:
        yield mask.bit_length()-1
        mask ^= 1 << (mask.bit_length()-1)


def _require(flag):
    if not flag:
        raise ValueError('large-host generator premise')


@cache
def _maximal(adj):
    """Bron-Kerbosch on the complement, omitting small maximal sets."""
    def visit(chosen, possible, excluded):
        if (chosen | possible).bit_count() < 17:
            return
        if not possible:
            if not excluded:
                yield chosen
            return
        pivot = min(_labels(possible | excluded),
                    key=lambda i: (adj[i] & possible).bit_count())
        for i in _labels((adj[pivot] | 1 << pivot) & possible):
            possible &= ~(1 << i)
            yield from visit(chosen | 1 << i, possible & ~adj[i], excluded & ~adj[i])
            excluded |= 1 << i
    return tuple(visit(0, (1 << len(adj))-1, 0))


@cache
def _phases(g, plain, boundary):
    _require(len(g) == 920)
    old = ((1 << 146)-64) | boundary
    # Recover twin classes from the actual neighbourhoods.
    twins = {}
    for i in range(146, len(g)):
        twins[g[i]] = twins.get(g[i], 0) | (1 << i)
    _require(len(twins) == 72)
    adj = []
    for row, block in twins.items():
        _require(block.bit_count() <= 11 and not row & block)
        _require(all((nbr & block) == (block if (row >> v) & 1 else 0)
                     for v, nbr in enumerate(g)))
        adj.append(sum(1 << i for i, other in enumerate(twins.values()) if row & other))
    core = tuple(m & old for m in g[:146])
    _require(next(plain(core, old, 41), None) is None)
    # At most 16 classes contribute at most 176 in addition to the 40.
    full, check = [], set()
    for support in _maximal(tuple(adj)):
        if support.bit_count() == 18:
            full.append(support)
            check.update(support ^ (1 << i) for i in _labels(support))
        else:
            _require(support.bit_count() == 17)
            check.add(support)
    _require(len(full) == 6 and len(check) == 891)

    def allowed(mask):
        prefix, groups = old, []
        for i, (row, group) in enumerate(twins.items()):
            if mask >> i & 1:
                prefix &= ~row
                groups.append(group)
        return prefix, groups

    for mask in check:
        prefix, groups = allowed(mask)
        minimum = 218 - sum(block.bit_count() for block in groups)
        _require(next(plain(core, prefix, minimum), None) is None)
    return core, [allowed(mask) for mask in full]


def independent(g, pool, k, plain):
    _require(0 <= pool < (1 << len(g)) and k >= 218)
    core, phases = _phases(tuple(g), plain, pool & 63)
    for prefix, groups in phases:
        available = [group & pool for group in groups]
        if not all(available):
            continue
        suffix = sum(available)
        size = suffix.bit_count()
        for r in range(k-size, 41):
            selected = list(plain(core, prefix & pool, r))
            if not selected:
                break
            for part in selected:
                for drop in combinations(_labels(suffix), size+r-k):
                    tail = suffix
                    for i in drop:
                        tail ^= 1 << i
                    if all(tail & group for group in available):
                        yield part | tail
