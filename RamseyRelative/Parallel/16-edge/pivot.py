"""Finite regression for Pivot.md. All exterior vertex sets are bitmasks."""
from itertools import combinations, product
from functools import reduce
from operator import or_
from check import NEW, SETS, graph, hits

assert __debug__


def subsets(mask):
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x-1) & mask


def singleton_bits(mask):
    while mask:
        v = mask & -mask
        yield v
        mask ^= v


def test(n, cap):
    pairs = list(combinations(range(n), 2))
    counts = dict(graphs=0, anchors=0, pivots=0, assignments=0, splits=0,
                  split_yes=0, singleton=0, adjacent=0, short=0, far=0)
    allv = (1 << n)-1
    for flags in product((0, 1), repeat=len(pairs)):
        edges = [e for e, keep in zip(pairs, flags) if keep]
        if any(all(e in edges for e in combinations(t, 2)) for t in combinations(range(n), 3)):
            continue
        if n >= cap and any(not any(e in edges for e in combinations(t, 2))
                             for t in combinations(range(n), cap)):
            continue
        ind, ranks = graph(n, edges, cap)
        if cap == n == 5 and not ranks[2]:
            continue
        independent = set(ind)
        counts['graphs'] += 1
        top, near, low = map(ranks.get, (2, 3, 4))
        N = {i: 0 for i in singleton_bits(allv)}
        for x, y in edges:
            N[1 << x] |= 1 << y
            N[1 << y] |= 1 << x
        Nall = {a: reduce(or_, (N[x] for x in singleton_bits(a)), 0) for a in ind}
        cover = {k: {r for r in range(1 << n) if hits(r, ranks[k])} for k in ranks}
        tr = [a for a in ind if a in cover[2]]
        for a, z in product(tr, repeat=2):
            if a | z not in cover[3]:
                continue
            counts['anchors'] += 1
            outside = allv & ~(a | z)

            def direct(y, u, w, v, t):
                rows = dict(x=a, z=z, y=y, u=u, w=w, v=v, t=t)
                assert all(x in independent for x in rows.values())
                assert not any(rows[i] & rows[j] for i, j in NEW)
                return all(reduce(or_, map(rows.get, s)) in cover[len(s)] for s in SETS)

            for q in singleton_bits(outside):
                u = N[q]
                R = allv & ~(u | q)
                dom = [x for x in ind if x & ~R == 0]
                for y0 in dom:
                    if y0 & ~outside:
                        continue
                    for w0 in dom:
                        counts['pivots'] += 1
                        p1 = y0 | w0 in cover[2]
                        for v in dom:
                            if v & (w0 | z):
                                continue
                            for t in dom:
                                if t & (w0 | y0):
                                    continue
                                counts['assignments'] += 1
                                p2 = q | y0 | v in cover[2]
                                p3 = v | t in cover[2] and a | v | t in cover[3]
                                assert (p1 and p2 and p3) == direct(q | y0, u, q | w0, v, t)
                for l in tr:
                    if not q & l or a & l:
                        continue
                    y0 = l & ~(z | q)
                    H = z & ~u
                    assert y0 | H in cover[2]
                    for r in singleton_bits(H & ~a):
                        if N[r] & u or any(r & i and not y0 & i for i in top):
                            continue
                        assert direct(q | y0, u, q | (H & ~r), N[r], r)
                        counts['singleton'] += 1
                    for v in dom:
                        if z & v or q | y0 | v not in cover[2]:
                            continue
                        for t0 in dom:
                            if t0 & (z | y0):
                                continue
                            G = H & ~Nall[t0]
                            # Compare the split with all W and T choices, including
                            # states leaving H contacts unused.
                            feasible = False
                            for s in subsets(G):
                                p = all(i & H & ~s for i in top if not i & y0)
                                p &= all(i & s for i in top if not i & (v | t0))
                                p &= all(i & s for i in near if not i & (a | v | t0))
                                assert p == direct(q | y0, u, q | (H & ~s), v, t0 | s)
                                assert p == any(direct(q | y0, u, q | w, v, t0 | s)
                                                for w in subsets(H & ~s))
                                feasible |= p
                            counts['splits'] += 1
                            counts['split_yes'] += feasible

            # For the geometry checks choose one witness V,T for each Q.
            reps = {}
            for v in tr:
                if z & v:
                    continue
                for t in ind:
                    if a | v | t in cover[3]:
                        Q = outside & ~(v | t | Nall[v] | Nall[t])
                        if Q.bit_count() >= 2:
                            reps[Q] = v, t
            for Q, (v, t) in reps.items():
                for q, s in combinations(singleton_bits(Q), 2):
                    if s & N[q]:
                        counts['adjacent'] += 1
                        for y in ind:
                            if not y & (a | z | t):
                                assert direct(y, N[q], N[s], v, t) == all(
                                    y & i for i in top if i & (q | s))
                        continue
                    y = q | s
                    common = N[q] & N[s]
                    if not common:
                        counts['far'] += 1
                        assert direct(y, N[q] | s, N[s] | q, v, t)
                    else:
                        counts['short'] += 1
                        assert N[q] | s not in independent
                    forbidden = top + [i for i in near if not (i & a and i & z)]
                    forbidden += [i for i in low if not i & (a | z)]
                    assert direct(y, N[q], N[s], v, t) == all(i & y != y for i in forbidden)
                    for i, j in [(q, s), (s, q)]:
                        obstruction = [x for x in top if not x & y and not x & N[i] & ~N[j]]
                        assert direct(y, j | (N[i] & ~N[j]), N[j], v, t) == (not obstruction)
                        assert all(x & common and (x & N[j]).bit_count() >= 2 for x in obstruction)
    print('C', cap, 'n', n, *(f'{key}={value}' for key, value in counts.items()))


if __name__ == '__main__':
    ind, _ = graph(3, [(0, 1), (1, 2)], 4)
    assert 5 in ind and 6 not in ind
    print('path 0-1-2: centres 0,2 independent; old U={1,2} rejected')
    for n in range(3, 7):
        test(n, 4)
    for n in range(3, 6):
        test(n, 5)
