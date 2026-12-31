"""Small controls for LayerPacking. No search over graphs or caps."""
from itertools import product
from private_exchanges import edge, pairs, subsets, conflicts, safe


def check_batch():
    # A supported pair with two independent tips, one still waiting.
    # Extra bare contacts make the prescribed layer maximum.
    xset = set(range(5))
    top = set(range(5, 11))
    blocks = {0: {5, 6}, 1: {7}, 2: {8}, 3: {9}}
    cliques = [{0, 1}, {2, 3}]
    edges = {edge(0, 1), edge(2, 3), edge(0, 10)}
    for x, block in blocks.items():
        edges |= pairs(block | {x})
    edges |= pairs({4, 5, 6})
    bad = conflicts(xset | top, edges)
    assert max(len(u) for u in subsets(xset | top) if safe(u, bad)) == len(top)
    lists = {x: [f - {x} for f in bad if x in f and f - {x} <= top] for x in xset}
    footprints = [{t for t in top if any(edge(t, x) in edges for x in p)}
                  for p in cliques]
    assert footprints[0].isdisjoint(footprints[1])
    for p in cliques:
        for x in p:
            assert blocks[x] in lists[x]
            assert not any(edge(y, t) in edges for y in p - {x} for t in blocks[x])
    base = (top - set.union(*footprints)) | set.union(*blocks.values())
    assert base == top - {10}
    count = 0
    for left, right in product(*(list(subsets(p)) for p in cliques)):
        entrants = left | right
        for drops in product(*(blocks[x] for x in entrants)):
            u = (base - set(drops)) | entrants
            assert len(u) == len(base)
            assert safe(u, bad) == (left != cliques[0] and right != cliques[1])
            count += safe(u, bad)
    # At load one the waiting tip is blocked under both conventions.
    point_full = set.union(*blocks.values())
    edge_full = {frozenset(b) for b in blocks.values() if len(b) == 2}
    assert all(point_full & b for b in lists[4])
    assert all(b in edge_full for b in lists[4])
    assert all(b not in edge_full for b in lists[1])
    for q in subsets(top):
        blocked = {x for x in xset if all(q & b for b in lists[x])}
        for u in subsets(blocked):
            if not pairs(u) & edges:
                assert safe((top - q) | u, bad)
                assert len(u) <= len(q)
    return count


def table():
    # Check the incidence accounting for arbitrary missing layer patterns.
    checked = 0
    for m in range(1, 7):
        for b in range(1, m + 1):
            for used in subsets(range(m)):
                if len(used) > b:
                    continue
                missing = m - len(used) if len(used) < b else 0
                assert missing >= (m - b + 1) * (len(used) < b)
                assert missing >= b - len(used)
                if b == m:
                    assert missing == b - len(used)
                checked += 1
    return checked


if __name__ == "__main__":
    print("Safe switches:", check_batch(), "Layer patterns:", table())
