"""Finite regressions for ForbiddenPackings.md, with Python assertions enabled."""
from functools import lru_cache
from itertools import combinations


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def packings(sets):
    packs = [([], 0)]
    for f in sets:
        packs += [(p + [f], used | f) for p, used in packs if not used & f]
    size = max(len(p) for p, _ in packs)
    return [p for p, _ in packs if len(p) == size]


def exchange(full, old, j):
    return max(j.bit_count() + y.bit_count()
               - sum(bool(f & j or any(y & (1 << i) and f & v
                                       for i, v in enumerate(old))) for f in full)
               for y in subsets((1 << len(old)) - 1))


def small():
    v = 31
    pairs = [p for p in subsets(v) if p.bit_count() == 2]
    graphs = calls = 0
    for mask in range(1 << len(pairs)):
        edges = [p for i, p in enumerate(pairs) if mask >> i & 1]
        if any(sum(p & x == p for p in edges) == 6
               for x in subsets(v) if x.bit_count() == 4):
            continue
        graphs += 1
        tri = [t for t in subsets(v) if t.bit_count() == 3
               and sum(p & t == p for p in edges) == 3]
        forbidden = tri + [p for p in edges if not any(p & t == p for t in tri)]
        safe = [x for x in subsets(v) if all(f & x != f for f in forbidden)]
        rank = [max(x.bit_count() for x in safe if not x & j) for j in range(v+1)]
        for full in packings(forbidden):
            error = 5 - len(full) - rank[0]
            for row in subsets(v):
                if not row or any(p & row == p for p in edges):
                    continue
                for old in packings([f for f in forbidden if not f & row]):
                    calls += 1
                    f = {j: exchange(full, old, j) for j in subsets(row)}
                    assert f[0] == 0 and f[row] == row.bit_count()-len(full)+len(old)
                    for j in f:
                        assert rank[0]-rank[j] >= f[j]-error
                        for i in f:
                            assert f[i]+f[j] <= f[i | j]+f[i & j]
                            assert f[i] <= f[i | j]
    print(graphs, "graphs,", calls, "row and packing choices")


def incidence():
    # Base graph K4. Compute safe ranks by branching on an unhit forbidden set.
    edges = list(combinations(range(4), 2))
    q = len(edges)
    vertex_tri = [0]*4
    edge_tri, bare = [], []
    for j, (v, w) in enumerate(edges):
        a, b, y, i = (1 << (4*j+k) for k in range(4))
        vertex_tri[v] |= a
        vertex_tri[w] |= b
        edge_tri.append(a | b | y)
        bare.append(y | i)
    full = vertex_tri + bare
    forbidden = full + edge_tri
    all_v = (1 << (4*q))-1

    @lru_cache(None)
    def rank(left):
        for f in forbidden:
            if f & left == f:
                return max(rank(left ^ x) for x in (1 << i for i in range(4*q)) if f & x)
        return left.bit_count()

    row = sum(1 << (4*j+3) for j in range(q))
    assert packings(forbidden) == [full]
    assert packings([f for f in forbidden if not f & row]) == [edge_tri]
    assert rank(all_v) == 3*q-4 and rank(all_v ^ row) == 2*q
    for j in subsets(row):
        index = [k for k in range(q) if (1 << (4*k+3)) & j]
        deficit = max(len(y) - len({v for k in y for v in edges[k]})
                      for n in range(len(index)+1) for y in combinations(index, n))
        assert rank(all_v)-rank(all_v ^ j) == exchange(full, edge_tri, j) == deficit
    print(1 << q, "incidence row deletions")


def prices():
    count = 0
    for o in range(11):
        for m0 in range(o//2+1):
            for m in range(m0, o+1):
                for r in range(max(0, 2*m-o), 13):
                    w, k, g = o+r, o-m0, r-m+m0
                    # Worst case e0=K, with h=e-lambda, since h-e cancels.
                    for charge in range(g):
                        for b in range(1, g//(charge+1)+1):
                            if b == 1 and charge:
                                continue
                            d = w-m-charge
                            extra = g-charge-b+k
                            assert extra >= 0 and d >= b
                            assert w-b+extra <= 4*(d-b)
                            count += 1
    print(count, "price comparisons")


if __name__ == "__main__":
    small()
    incidence()
    prices()
