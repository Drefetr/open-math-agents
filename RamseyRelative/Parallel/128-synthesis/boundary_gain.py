"""Finite checks for BoundaryGain.md. Run with assertions enabled."""
from functools import lru_cache
from itertools import combinations


def subsets(w):
    t = w
    while t:
        yield t
        t = (t-1) & w
    yield 0


def conflicts(vertices, edges):
    edges = [e for e in edges if e & vertices == e]
    triangles = [t for t in map(sum, combinations(points(vertices), 3))
                 if sum(e & t == e for e in edges) == 3]
    return triangles + [e for e in edges if not any(e & t == e for t in triangles)]


def points(v):
    while v:
        yield v & -v
        v &= v-1


def check_tables():
    v = 31
    pairs = list(map(sum, combinations(points(v), 2)))
    count = 0
    for graph in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if graph >> i & 1]
        if any(sum(e & x == e for e in edges) == 6
               for x in subsets(v) if x.bit_count() == 4):
            continue
        forbidden = conflicts(v, edges)
        safe = {x for x in subsets(v) if not any(f & x == f for f in forbidden)}
        for r in subsets(v):
            outside = [t for t in subsets(r) if t in safe]
            rank = max(map(int.bit_count, outside))
            maximal = [t for t in outside if all(t | x not in safe for x in points(r ^ t))]
            for b in subsets(v ^ r):
                if b not in safe:
                    continue
                price = rank - max(t.bit_count() for t in outside if b | t in safe)
                candidates = []
                for s in maximal:
                    cuts = [f & s for f in forbidden if f & (b | s) == f]
                    cover = min(j.bit_count() for j in subsets(s) if all(j & c for c in cuts))
                    candidates.append(rank - s.bit_count() + cover)
                assert min(candidates) == price
                count += 1
    print(count, "frozen boundary prices")


def rank_function(forbidden):
    @lru_cache(None)
    def rank(v):
        for f in forbidden:
            if f & v == f:
                return max(rank(v ^ x) for x in points(f))
        return v.bit_count()
    return rank


def check_block(t):
    x = [0] + [1 << i for i in range(t)]
    a = [1 << (t+i) for i in range(t)]
    v = [1 << (2*t+i) for i in range(t)]
    y, z, p = [1 << (3*t+i) for i in range(3)]
    row = sum(x)
    w = row | sum(a)
    r = sum(v) | y | z
    all_v = w | r | p
    edges = {a[i] | v[i] for i in range(t)}
    edges.update(x[i] | v[i] for i in range(1, t))
    edges.update(a[j] | x[k] for j in range(1, t) for k in range(j+1, t+1))
    edges.update([x[1] | a[0], y | v[0], y | v[1], y | z, p | y, p | z])
    edges.update(p | leaf for leaf in x[1:])
    original = conflicts(all_v, edges)
    assert [f for f in original if f.bit_count() == 3] == [p | y | z]
    cap = t+2
    assert rank_function(original)(all_v) == cap
    sharp = p | y | z | sum(a)
    assert sharp.bit_count() == cap+1
    assert [f for f in original if sharp & f == f] == [p | y | z]
    frozen = conflicts(w | r, edges)
    assert all(f.bit_count() == 2 for f in frozen)
    rank = rank_function(frozen)
    assert rank(r) == t+1
    for j in subsets(row):
        assert rank(w ^ j) == t
        assert rank((w | r) ^ j) == cap - (j == row)
    repaired = frozen + [p | leaf for leaf in x[1:]]
    assert rank_function(repaired)(all_v) == cap
    assert rank(all_v ^ (p | y | z)) == cap-1
    # Deleting vertices in W cannot change the unique triangle.
    # Recompute it when p disappears, so yz then becomes bare.
    old_rank = rank_function(original)
    for j in subsets(w):
        assert old_rank(all_v ^ j) == cap
        drop = cap - rank((w | r) ^ j)
        assert 0 <= drop <= 1 and j.bit_count()+1 >= (t+1)*drop
    return 2 << (2*t)


if __name__ == "__main__":
    check_tables()
    print(sum(check_block(t) for t in range(3, 7)), "nested block deletions")
