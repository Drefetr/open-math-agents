"""Local checks for PrivateRectangles.md, with assertions enabled."""
from itertools import product
from cut_rewiring import edge, powers, matching, safe, rank
from hole_projections import check_wiring


def rect(f, x, y):
    return frozenset((u, v) for u, v in f if u in x and v in y)


def check_matching():
    x, y = set(range(3)), set(range(3, 6))
    cases = tests = 0
    for f in powers(list(product(x, y))):
        base = matching(f)
        h = len(base)
        critical = {e for e in base if len(matching(f-{e})) < h}
        if not critical:
            continue
        cases += 1
        reach = {(i, j) for i, j in product(base, repeat=2)
                 if i != j and (i[0], j[1]) in f}
        for mid in base:
            reach.update((i, j) for i, j in product(base, repeat=2)
                         if (i, mid) in reach and (mid, j) in reach)
        width = 0
        for k in powers(critical):
            tests += 1
            anti = not any((i, j) in reach for i, j in product(k, repeat=2))
            assert anti == (len(matching(f-k)) == h-len(k))
            private = [(u, v) for u in powers(x) for v in powers(y)
                       if len(u)+len(v) == len(x)+len(y)-h+len(k) and rect(f, u, v) == k]
            assert bool(private) == anti
            if anti:
                width = max(width, len(k))
        assert len(f) >= h+len(critical)-width
        for u, v in product(powers(x), powers(y)):
            k = rect(f, u, v)
            if len(k) == width and k <= critical and len(u)+len(v) == 6-h+width:
                both = len({b for a, b in f if a in u}) + len({a for a, b in f if b in v})
                assert both <= len(f)-len(critical)+2*width
    print(cases, "graphs with critical edges,", tests, "joint exposure checks")


def check_holes():
    # All original crossing patterns on two fixed shores, varying old/new blockers.
    a, b = {0, 1}, {2, 3, 4}
    v = a | b
    grid = set(product(a, b))
    tests = positive = sharp = 0
    slacks = {}
    for inside in powers([edge(0, 1), edge(2, 3), edge(3, 4), edge(2, 4)]):
        def clashes(e, f):
            i, j = e
            s, t = f
            return (i == s and edge(j, t) in inside) or (j == t and edge(i, s) in inside)
        legal = [f for f in powers(grid) if not any(clashes(e, z) for e, z in product(f, repeat=2))]
        for u, w in product(safe(a, inside), safe(b, inside)):
            cells = set(product(u, w))
            if not cells:
                continue
            groups = [f for f in legal if all(any(clashes(e, z) for z in f) for e in cells)
                      and all(any(clashes(e, z) for e in cells) for z in f)]
            if not groups:
                continue
            for old in powers(grid):
                g = inside | {edge(*e) for e in old}
                if any(sum(e <= v-{i} for e in g) == 6 for i in v):
                    continue
                cap = rank(v, g)
                j = len(u)+len(w)-cap
                if j <= 0:
                    continue
                for f in groups:
                    tests += 1
                    ends = {z: set(z) & (u | w) for z in f}
                    assert all(len(s) == 1 for s in ends.values())
                    hit = set().union(*ends.values())
                    single = {i for i in hit if sum(i in z for z in f) == 1
                              and any(i in z for z in old & f)}
                    positive += bool(single)
                    report, = check_wiring(a, b, g, f, cap, [(u, w)])
                    s = len(hit)-j
                    slacks[s] = slacks.get(s, 0)+1
                    assert report.slack == s and report.endpoints == hit
                    assert report.violation is None
                    free = hit-report.singletons
                    assert single <= free
                    for subset in powers(hit):
                        direct = ((u | w)-hit) | subset
                        assert (direct in safe(v, g)) == (not any(
                            p <= subset for p in report.sources))
                    if s == 0:
                        assert not free
                    if s == 1:
                        assert len(free) <= 3
                        assert all(p in report.sources and p in g
                                   for p in powers(free) if len(p) == 2)
                    for shore in (u, w):
                        # M(0), M(1), M(2), M(3); the local host has five vertices.
                        if s < 4:
                            assert len(shore & free) <= (0, 2, 5, 8)[s]
                    for keep in powers(single):
                        if any(e <= keep for e in g):
                            continue
                        left = (u | w) - (hit-keep)
                        assert left in safe(v, g)
                        assert len(hit) >= j+len(keep)
                        sharp += bool(keep) and len(hit) == j+len(keep)
    print(tests, "positive holes,", positive, "with old singletons,", sharp, "tight charges")
    print("projected holes by slack", slacks)
    assert sharp and 0 in slacks and 1 in slacks


if __name__ == "__main__":
    check_matching()
    check_holes()
