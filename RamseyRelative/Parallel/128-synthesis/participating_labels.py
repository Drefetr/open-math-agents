"""Small independent checks for ParticipatingLabels.md. Standard library."""
from itertools import combinations
from random import Random
from seed_payment import conflicts, subsets


def safe(t, f):
    return not any(a <= t for a in f)


def check_local():
    rng = Random(151)
    passes = matches = active = 0
    for _ in range(220):
        v = frozenset(range(7))
        edges = {frozenset(e) for e in combinations(v, 2) if rng.random() < .38}
        try:
            f = conflicts(v, edges)
        except AssertionError:  # reject K4
            continue
        tops = [t for t in subsets(v) if safe(t, f)]
        cap = max(map(len, tops))
        j = rng.choice(tops[1:])
        k = frozenset(x for x in j if rng.random() < .35)
        labels = frozenset(x for x in j-k if rng.random() < .4)
        delta = cap-max(len(t) for t in tops if j <= t)
        d = len(j)+delta
        n = frozenset().union(*(e for e in edges if e & j))-j
        a = frozenset(x for x in n if not safe(j | {x}, f))
        h = {e-j for e in f if len(e-j) == 2 and e & j and not (e & a)}
        g = conflicts(v-k, edges)
        out = [t for t in subsets(v-k) if safe(t, g)]
        local = [t for t in out if t <= j | n]

        def weight(t):
            return len(t)+len(t & labels)

        def alpha(t):
            return max(len(i) for i in subsets(t & (n-a)) if safe(i, h))

        for t in local:
            brute = min(len(z) for z in subsets(t-j) if safe((t-z) | j, f))
            assert brute == len(t-j)-alpha(t)
        rank = max(map(weight, out))
        if all(weight(t) <= d+alpha(t) for t in local if t & labels):
            assert rank <= cap
            active += 1
        for drop in range(d+1):
            if not all(weight(t) <= d-drop+alpha(t) for t in local):
                break
            passes += 1
            assert rank <= cap-drop
            covers = [p for p in subsets(n-a) if all(p & e for e in h)]
            for p in covers:
                if len(p) > len(covers[0]):
                    break
                b = j | a | p
                inner = conflicts(b-k, edges)
                t = max((s for s in subsets(b-k) if safe(s, inner)), key=weight)
                excess = weight(t)-d+drop
                if excess <= 0:
                    continue
                matches += 1
                i = max((s for s in subsets(t & p) if safe(s, h)), key=len)
                assert len(i) >= excess and safe(i | j, f)
                for u in subsets(i):
                    assert len(frozenset().union(*(e for e in h if e & u))-p) >= len(u)
    assert passes and active and matches
    print("full tests, active tests, positive cover excesses:", passes, active, matches)


def check_cells():
    cases = 0
    for m, graph in [(2, [(0, 1)]), (4, [(0, 1), (0, 2), (0, 3)]),
                     (4, [(0, 1), (1, 2), (2, 0)])]:
        labels = frozenset(range(m))
        edges = {frozenset((v, v+m)) for v in labels}
        cells = {}
        for i, (u, v) in enumerate(graph*2):
            a, z, c, w, b = range(2*m+5*i, 2*m+5*i+5)
            cells[c] = (frozenset((a, z, c, w, b)), {u, v})
            edges.update(frozenset(e) for e in
                         [(a,z), (a,c), (z,c), (a,w), (z,w), (w,b), (a,u), (z,v)])
        vertices = frozenset(range(2*m+5*len(cells)))
        cap = m+3*len(cells)
        for k in subsets(cells):
            f = conflicts(vertices-k, edges)
            assert all(any(e == {v, v+m} for e in f) for v in labels)
            assert all(any(e-j == set() for j, _ in cells.values())
                       for e in f if not e & labels)
            for s in subsets(labels):
                actual = m
                for c, (cell, ends) in cells.items():
                    actual += max(len(t) for t in subsets(cell-k) if safe(t | s, f))
                loss = sum(len(s & cells[c][1]) for c in k)
                loss += sum(ends <= s for c, (_, ends) in cells.items() if c not in k)
                assert actual == cap-loss
                cases += 1
    print("conditional cell comparisons:", cases)


if __name__ == "__main__":
    check_local()
    check_cells()
