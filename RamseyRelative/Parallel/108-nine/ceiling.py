"""Small extension and order checks for Endpoints.md, standard library only."""
from functools import cache
from itertools import combinations_with_replacement
from check import degree_bound, graph, subsets

H11 = "01 23 04 15 26 37 48 58 68 78 49 59 6A 7A 9A"
H14 = H11 + " BC BD 0C 1D 4D"
SIZES = [s for s in combinations_with_replacement(range(1, 6), 4) if sum(s) == 12]


def by_sets():
    # Generate rows and obstructions as actual independent subsets.
    def families(g):
        fam = [[] for _ in range(7)]
        for group in subsets(range(len(g))):
            if all(not g[i] & group for i in group):
                fam[len(group)].append(group)
        return fam

    h = families(graph(11, H11))
    assert h[4] and not any(h[5:])
    assert [u for u in h[2] if all(t & (u | {0}) for t in h[4])] == [{1, 4}]
    groups = families(graph(14, H14))
    assert [len(f) for f in groups] == [1, 14, 71, 164, 175, 70, 0]

    @cache
    def misses(blocked, need):
        return any(t.isdisjoint(blocked) for t in groups[need])

    out = {}
    for sizes in SIZES:
        counts = [0]*4

        def visit(rows):
            k = len(rows)
            for v in groups[sizes[k]]:
                for prev in subsets(range(k)):
                    # Repeated rows still occur at distinct positions.
                    blocked = v.union(*(rows[i] for i in prev))
                    if prev and misses(blocked, 6-len(prev)):
                        break
                else:
                    counts[k] += 1
                    if k < 3:
                        visit(rows+[v])

        visit([])
        out[sizes] = counts
    return out


def by_masks():
    # Independent description by open neighbourhoods and an include/exclude
    # table computing alpha on every induced subgraph.
    ns = [sum(1 << int(v, 16) for v in word)
          for word in "14C 05D 36 27 089D 189 28A 38A 4567 45A 679 CD 0B 14B".split()]
    for n, literal in [(11, H11), (14, H14)]:
        full = (1 << n)-1
        assert [x & full for x in ns[:n]] == [sum(1 << j for j in v)
                                               for v in graph(n, literal)]
        alpha = [0]
        for mask in range(1, full+1):
            u = mask.bit_length()-1
            rest = mask ^ (1 << u)
            alpha.append(max(alpha[rest], 1 + alpha[rest & ~ns[u]]))
        if n == 11:
            assert [x for x in range(full+1) if x.bit_count() == alpha[x] == 2
                    and alpha[full & ~(x | 1)] < 4] == [18]

    by_size = {k: [x for x in range(full+1) if x.bit_count() == alpha[x] == k]
               for k in range(1, 6)}
    out = {}
    for a, b, c, d in SIZES:
        first = [(x, y) for x in by_size[a] for y in by_size[b]
                 if alpha[full ^ (x | y)] < 5]
        next3 = [(x, y, z) for x, y in first for z in by_size[c]
                 if alpha[full ^ (x | z)] < 5 and alpha[full ^ (y | z)] < 5
                 and alpha[full ^ (x | y | z)] < 4]
        last = 0
        for x, y, z in next3:
            for w in by_size[d]:
                if (max(alpha[full ^ (w | u)] for u in (x, y, z)) < 5 and
                        max(alpha[full ^ (w | u | v)] for u, v in ((x,y),(y,z),(z,x))) < 4
                        and alpha[full ^ (x | y | z | w)] < 3):
                    last += 1
        out[a, b, c, d] = [len(by_size[a]), len(first), len(next3), last]
    return out


def bounds():
    for integral in (False, True):
        r = [0]
        for k in range(1, 12):
            def profile(n):
                return {d: n*d - 2*d*d - 2*r[n-1-d]
                        for d in range(max(0, n-len(r)), min(n-1, k)+1)}

            if k == 6:
                assert all(f - 2*(d == 4) <= 13*d-50 for d, f in profile(19).items())
            if k == 7:
                assert all(v <= 20*(d-4) and (v == 20*(d-4)) == (d == 4)
                           for d, v in profile(23).items())
            if k == 8:
                assert all(v <= 24*d-128 and (v == 24*d-128) == (d in (5, 6))
                           for d, v in profile(30).items())
            if k == 11:
                for n, a, b in [(58, 30, 44), (59, 13, 43), (60, -2, 44)]:
                    assert all(f <= a - b*(11-d) for d, f in profile(n).items())
            r = degree_bound(k, r, integral)
            for (rank, n), new in {(5, 14): 20, (6, 19): 37, (8, 30): 81}.items():
                if k == rank:
                    assert r[n] == new-1
                    r[n] = new
            if k == 7:
                assert r[23] == 46
            if k == 10:
                assert len(r) == 52 and r[46:49] == [183, 197, 210]
        print("integral" if integral else "relaxed", "ceiling", len(r)-1,
              "edges at 58 and 59", r[58:])
        assert len(r) == 60 and r[58:] == [300, 316]


if __name__ == "__main__":
    bounds()
    counts = by_masks()
    assert counts == by_sets()
    for size, visits in counts.items():
        print(''.join(map(str, size)), *visits[1:])
        assert visits[-1] == 0
