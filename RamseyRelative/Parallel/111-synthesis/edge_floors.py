"""Independent arithmetic control for 108 Endpoints §5 and the marked-edge budget.

Only the standard library is needed. Integer supporting lines certify the
successive edge floors. This control takes the graph-theoretic reductions in
108 and the separately verified lower bound M(13) >= 66 as paper inputs.
"""

from itertools import combinations as choose, combinations_with_replacement

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def profile(n, k, prev):
    # Off N[v] there remain n-1-d vertices of cap k-1. The incident
    # edges removed number exactly the sum of the neighbour degrees.
    return {d: n*d - 2*d*d - 2*prev[n-1-d]
            for d in range(max(0, n-len(prev)), min(n-1, k)+1)}


def next_floors(k, prev):
    out = [0]
    for n in range(1, len(prev)+k+2):
        f = profile(n, k, prev)
        if max(f.values(), default=-1) < 0:
            return out
        # For any s>0 take b such that F(d) <= s*d - b for every d.
        # Since sum F >= 0, 2*s*e >= b*n. Any finite slope list works.
        lower = (n*min(f)+1)//2
        for s in range(1, 128):
            b = min(s*d-v for d, v in f.items())
            lower = max(lower, -((-n*b)//(2*s)))
        if 2*lower > n*max(f):
            return out
        out.append(lower)
    raise AssertionError("empty degree interval expected")


def small_profiles(n, k, edges, prev):
    """Feasible degree strings at the two small equality inputs."""
    f = profile(n, k, prev)
    # Deleted neighbours each have degree at least one.
    allowed = [d for d in f if edges-prev[n-1-d] >= d]
    return [ds for ds in combinations_with_replacement(allowed, n)
            if sum(ds) == 2*edges and sum(f[d] for d in ds) >= 0]


def independent_sets(n, edges):
    # The graphs here have at most fourteen points.
    assert all(0 <= i < j < n for i, j in edges)
    masks = [1 << i | 1 << j for i, j in edges]
    return [s for s in range(1 << n) if all(s & e != e for e in masks)]


def inputs(f3, f4):
    profiles = small_profiles(11, 4, 15, f3)
    # At 19 edges the four twos are a separate cycle. The rest would
    # have order ten and cap three.
    assert small_profiles(14, 5, 19, f4) == [(2,)*4 + (3,)*10]
    assert 19-f4[11] == 4 and len(f3)-1 < 10
    assert all(ds[0] == 2 for ds in small_profiles(14, 5, 20, f4))
    # In both equality graphs a two has a two and a three as neighbours.
    # Three consecutive twos would leave degree <=1 after deletion.
    assert 15-f3[8] == 20-f4[11] == 5
    assert 8-1-5 == 11-1-(len(f3)-1) == 2
    assert [ds for ds in profiles if ds.count(2) % 2 == 0] == [(2,)*4 + (3,)*6 + (4,)]
    assert 15-f3[7] == 9

    # In H11 label the pairs of twos 01 and 23, their spokes 4..7,
    # the four 8, and the two remaining threes 9,10. Try every split.
    base = {(0, 1), (2, 3), (9, 10)}
    base.update((i, 4+i) for i in range(4))
    base.update((i, 8) for i in range(4, 8))
    splits = {}
    for first in choose(range(4, 8), 2):
        edges = base | {(i, 9 if i in first else 10) for i in range(4, 8)}
        sets = independent_sets(11, edges)
        if max(map(int.bit_count, sets)) == 4:
            splits[first] = edges, sets
    assert set(splits) == {(4, 5), (6, 7)}
    edges, sets = splits[4, 5]
    # Reinsert B,C,D as 11,12,13. All choices of C's contact lead to
    # the same graph up to the two pair swaps and interchange of pairs.
    for x in range(4):
        allowed = []
        for u, v in choose(range(11), 2):
            if (u, v) in edges:
                continue
            hit = (1 << x) | (1 << u) | (1 << v)
            if all(t & hit for t in sets if t.bit_count() == 4):
                allowed.append((u, v))
        assert allowed == [(x ^ 1, x+4)]
    h14 = edges | {(11, 12), (11, 13), (0, 12), (1, 13), (4, 13)}
    assert len(h14) == 20
    assert all(any(pair not in h14 for pair in choose(t, 2))
               for t in choose(range(14), 3))
    return independent_sets(14, h14)


def no_extension(sets):
    # At rank six and 36 edges, equality at one four would require
    # four nonempty independent rows on H14, total row size twelve.
    # A bit in misses[j][r] identifies a j-set disjoint from row r.
    rows = [s for s in sets if s]
    assert max(map(int.bit_count, rows)) == 5
    families = {j: [s for s in rows if s.bit_count() == j] for j in range(1, 6)}
    assert [len(g) for g in families.values()] == [14, 71, 164, 175, 70]
    misses = {j: {r: sum(1 << i for i, t in enumerate(families[j]) if not r & t)
                  for r in rows} for j in (3, 4, 5)}
    # Two rows must jointly hit every five-set. Form their compatibility
    # graph first. Its loops are allowed, since rows could repeat.
    neighbours = {r: {s for s in rows if not misses[5][r] & misses[5][s]}
                  for r in rows}
    counts = {}
    for sizes in combinations_with_replacement(range(1, 6), 4):
        if sum(sizes) != 12:
            continue
        a, b, c, d = sizes
        pairs = triples = 0
        for x in families[a]:
            for y in neighbours[x].intersection(families[b]):
                pairs += 1
                both = neighbours[x] & neighbours[y]
                for z in both.intersection(families[c]):
                    if misses[4][x] & misses[4][y] & misses[4][z]:
                        continue
                    triples += 1
                    for w in both.intersection(neighbours[z], families[d]):
                        if any(misses[4][u] & misses[4][v] & misses[4][w]
                               for u, v in choose((x, y, z), 2)):
                            continue
                        assert misses[3][x] & misses[3][y] & misses[3][z] & misses[3][w]
        counts[sizes] = (pairs, triples)
    assert list(counts.values()) == [(0, 0), (4, 0), (40, 0), (40, 8),
                                    (100, 16), (100, 120), (670, 320), (3534, 4536)]
    print("H11 and H14 verified, passing row quadruples 0 across", len(counts), "profiles")


def tight_line(f, slope, constant):
    assert all(v <= slope*d + constant for d, v in f.items())
    return {d for d in f if f[d] == slope*d + constant}


def main():
    floors = [[0]]
    for k in range(1, 12):
        prev = floors[-1]
        current = next_floors(k, prev)
        if k == 5:
            assert current[14] == 19
            no_extension(inputs(floors[3], prev))
            current[14] = 20
        if k == 6:
            assert current[19] == 36 and prev[17:19] == [38, 45]
            # The row test excludes neighbour sum 16 at every four.
            assert 36-prev[14] == 16
            f = profile(19, k, prev)
            f[4] -= 2
            tight_line(f, 13, -50)
            assert 13*72 - 50*19 < 0
            current[19] = 37
        if k == 7:
            assert current[23] == 46
            assert tight_line(profile(23, k, prev), 20, -80) == {4}
            assert 20*92 - 80*23 == 0
        if k == 8:
            assert current[30] == 80
            assert tight_line(profile(30, k, prev), 24, -128) == {5, 6}
            assert 24*160 - 128*30 == 0
            # Equality at all deletions makes the sixes induce a
            # four-regular graph; deleting a six leaves degree four
            # at every nonadjacent six. Count two-step walks.
            sixes = 160-5*30
            local = (80-prev[23])-5*6
            assert (sixes, local) == (10, 4)
            assert local*(local-1) > (sixes-1-local)*(6-4)
            current[30] = 81
        floors.append(current)
    ceilings = [len(g)-1 for g in floors]
    assert ceilings == [0, 2, 5, 8, 13, 18, 23, 29, 36, 43, 51, 59]
    assert floors[10][46:49] == [183, 197, 210]
    print("Order ceilings, ranks 1 through 11", *ceilings[1:])
    # At loss nine, m+8=M(13)>=66. Check the last two orders and
    # exclude the next one by its individual degree inequalities.
    for m, intercept, slope in [(58, 30, 44), (59, 13, 43), (60, -2, 44)]:
        f = profile(m, 11, floors[10])
        tight_line(f, slope, intercept-11*slope)
        if m == 60:
            assert max(f.values()) < 0
            continue
        edge_floor = floors[11][m]
        # Both signed sides have at least edge_floor edges, and their
        # orders agree. Summing edge counts gives 2e(host) minus marks.
        marks = 2*((11*m)//2) - 2*edge_floor
        assert (edge_floor, marks) == {58: (300, 38), 59: (316, 16)}[m]
        assert marks <= {58: 38, 59: 17}[m]
        print("Order", m, "side edge floor", edge_floor, "marked edges at most", marks)


if __name__ == "__main__":
    main()
