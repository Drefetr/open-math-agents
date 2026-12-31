"""Regression checks for TipRecords.md, using assertions."""
from itertools import combinations, product
from common_witnesses import double
from cut_rewiring import edge, powers, conflicts
from matched_contacts import nb


def path_filter(r, m):
    pool = set(range(1, 2*r+1))
    w = 2*r+1
    g = {edge(x, w) for x in pool}
    for x in pool:
        y = x+1 if x % 2 else x-1
        a = w+3*x-2
        g.add(edge(x, y))
        g.update(edge(x, z) for z in (a, a+1, a+2))
        g.update(edge(i, j) for i, j in
                 [(w, a), (a, a+1), (a+1, a+2), (a+2, y)])
    fresh = w+6*r+1
    for x, y in combinations(pool, 2):
        for _ in range(m):
            g.update([edge(x, fresh), edge(y, fresh)])
            fresh += 1
    for x, y in combinations(pool, 2):
        tips = nb(g, x) & nb(g, y)
        assert len(tips) >= m
        if edge(x, y) in g:
            active = {v for v in tips if all((nb(g, v) & nb(g, i))-pool
                                            for i in (x, y))}
            assert active == {w}


def realization(k, families):
    # Check the actual core and contacts. Optimize the banks after eliminating
    # the three-edge paths, and count filler leaves separately.
    tips = set(range(3, 7))
    sides = (1, 2)
    g = {edge(1, 2)}
    z = {(i, v): 10*i+v for i in sides for v in tips}
    for i in sides:
        b = 30+i
        g.update([edge(b, i), edge(b, b+10)])
        for v in tips:
            w = z[i, v]
            g.update([edge(i, v), edge(w, i), edge(w, v), edge(w, b),
                      edge(w, w+50)])
    vertices = set().union(*g)
    bad = conflicts(vertices, g)
    assert sum(len(c) == 3 for c in bad) == 5*len(tips)
    base = 3*len(tips)+6+2*(k-1)
    second = base-2*k-1
    states = {}
    for i in sides:
        states[i] = {}
        for chosen in powers(tips):
            # One state per bank is possible exactly when all required z's
            # have been chosen instead of their private alternatives.
            permitted = [b for b in families[i] if b <= chosen]
            states[i][chosen] = 2 if permitted else 0
    best = [-1]*(k+2)
    for old in powers(sides):
        region = 0
        for ts in powers(tips):
            if len(old) == 2 and ts:
                continue
            val = len(ts)+2
            for i in sides:
                # Allow absent z,a pairs so that a state can still be used.
                allowed = tips-ts if i in old else tips
                val += max(len(allowed | (tips-set().union(*bs)))+len(bs)
                           for bs in [(), *((b, b) for b in families[i])])
            region = max(region, val)
        for f in range(k):
            j = len(old)+f
            best[j] = max(best[j], j+max(second, region+2*(k-1-f)))
    assert all(base-max(best[q:]) == min(k, q) for q in range(k+2))
    h = double(g, sides)
    checks = 0
    for lost in powers(tips):
        split = {1: lost, 2: tips-lost}
        out = h - {edge(-i, v) for i in sides for v in split[i]}
        new_bad = conflicts(vertices | {-1, -2}, out)
        assert edge(-1, -2) in new_bad and bad <= new_bad
        for i in sides:
            works = False
            for chosen in powers(tips):
                if not states[i][chosen]:
                    continue
                # Other side has every z, no b selected.
                t = {-i, 41, 42} | tips | {z[3-i, v] for v in tips}
                t.update(z[i, v]+(0 if v in chosen else 50) for v in tips)
                ok = not any(c <= t for c in new_bad)
                assert ok == (chosen <= split[i])
                works |= ok
                checks += 1
            assert works == any(b <= split[i] for b in families[i])
    return checks


def payment():
    for a, b in product((0, 1), repeat=2):
        # Two disjoint three-edge paths.
        allowed = [bits for bits in product((0, 1), repeat=4)
                   if all(not (a*x or x*y or y*b) for x, y in
                          (bits[:2], bits[2:]))]
        assert max(map(sum, allowed)) == 2-2*a*b


if __name__ == "__main__":
    payment()
    path_filter(4, 7)
    all_pairs = list(map(set, combinations(range(3, 7), 2)))
    print("Demand checks", realization(1, {1: all_pairs, 2: all_pairs}),
          realization(5, {1: [{3, 4}, {4, 5, 6}], 2: [{3, 6}]}))
