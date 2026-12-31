"""Finite checks for private exchanges. No graph enumeration or external libraries."""
from itertools import combinations, product
from math import comb


def edge(x, y):
    return frozenset((x, y))


def pairs(s):
    return {edge(x, y) for x, y in combinations(s, 2)}


def subsets(s):
    for k in range(len(s)+1):
        yield from map(frozenset, combinations(s, k))


def conflicts(v, edges):
    assert not any(pairs(t) <= edges for t in combinations(v, 4))
    triangles = {frozenset(t) for t in combinations(v, 3) if pairs(t) <= edges}
    return triangles | {e for e in edges if not any(e < t for t in triangles)}


def safe(s, bad):
    return not any(e <= s for e in bad)


def example():
    outside = [{0, 1, 2}, {3, 4}]
    fresh = {0: {5, 6}, 1: {7}, 2: {8, 9}, 3: {10}, 4: {11, 12}}
    old = {x: {13+x} for x in fresh}
    core = {18, 19}
    edges = set().union(*(pairs(p) for p in outside))
    for requests in (fresh, old):
        for x, block in requests.items():
            edges |= pairs(block | {x})
    bad = conflicts(range(20), edges)
    base = set().union(*fresh.values())
    assert safe(base | core, bad)
    for req in (fresh, old):
        for x, b in req.items():
            assert b | {x} in bad
            assert all(edge(y, i) not in edges for y in fresh if x != y for i in b)
    # Check every switch and every choice of the point to omit.
    outcomes = set()
    for a, b in product(*(list(subsets(p)) for p in outside)):
        added = a | b
        for dropped in product(*(fresh[x] for x in added)):
            candidate = (base - set(dropped)) | added | core
            assert safe(candidate, bad) == (a != outside[0] and b != outside[1])
            assert len(candidate) == len(base) + len(core)
            if safe(candidate, bad):
                outcomes.add(frozenset(candidate))
    assert len(outcomes) == (3*2*3-4)*(2*3-2)
    # Make a prescribed contact nonprivate. Its exterior edge is now covered.
    edges.add(edge(1, 13))
    assert any(edge(1, i) in edges for i in old[0])
    assert edge(0, 1) in pairs({x for x in fresh if edge(x, 13) in edges})
    return len(outcomes)


def trigger_check():
    # Two anticomplete records. One contact source participates in two obstructions.
    records = [{0, 1, 2, 3}, {4, 5, 6, 7, 8}]
    exterior = {9, 10, 11, 12}
    edges = {edge(0, 1), edge(0, 2), edge(1, 3), edge(4, 5), edge(5, 8)}
    edges |= pairs({4, 6, 7})
    edges |= {edge(9, i) for i in (2, 3, 6)}
    edges |= pairs({7, 10, 11}) | {edge(12, 2)}
    bad = conflicts(range(13), edges)
    def rank(r, u):
        return max(len(q) for q in subsets(r) if safe(u | q, bad))
    losses = {}
    for u in subsets(exterior):
        if not safe(u, bad):
            continue
        value = 0
        for r in records:
            local = rank(r, u)
            proj = {}
            for c in bad:
                if c <= r | u and c & r and c & u:
                    proj[c & r] = c - r
            kept = set().union(*proj.values())
            assert rank(r, kept) == local
            assert local == rank(r, set()) or len(proj) >= 2
            value += local
        assert value == rank(set.union(*records), u)
        losses[u] = 5 - value
    assert losses[frozenset({9, 10, 11})] == 2
    assert losses[frozenset({9})] == 1
    assert all(losses[u] <= losses[v] for u in losses for v in losses if u <= v)
    return len(losses)


def spent_pairs():
    # Reusing a point alone is legal. Reusing a nonedge pair is not.
    prior = [{0, 1, 2, 3, 4, 5}, {0, 6, 7, 8}, {2, 6, 9, 10}]
    used = set().union(*(pairs(p) for p in prior))
    assert len(used) == sum(comb(len(p), 2) for p in prior)
    remaining = set(range(12)) - {0, 2}
    free = [s for s in subsets(remaining) if not (pairs(s) & used)]
    v = len(remaining)
    assert max(map(len, free)) * (v+2*len(used & pairs(remaining))) >= v*v
    assert all(len(s & p) <= 1 for s in free for p in prior)


if __name__ == "__main__":
    spent_pairs()
    print("Exterior selections checked:", trigger_check())
    print("Distinct equal-order switches checked:", example())
