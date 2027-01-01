"""Deterministic local checks for ExteriorExchange.md, standard library only."""
from itertools import combinations, product
from random import Random


def subsets(a):
    a = sorted(a)
    for k in range(len(a) + 1):
        for b in combinations(a, k):
            yield frozenset(b)


def rank(rows, allowed):
    owner = {}

    def visit(i, seen):
        for x in rows[i] & allowed:
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or visit(owner[x], seen):
                owner[x] = i
                return True
        return False

    return sum(visit(i, set()) for i in range(len(rows)))


def union(sets):
    return frozenset().union(*sets)


def check_formula(rows, fresh, s):
    old = rank(rows, s)
    g = len(rows) - old
    best = 0
    for b in subsets(range(len(fresh))):
        x = union(fresh[i] for i in b)
        cost = len(x) + rank(rows, s - x) - old
        fixed = max(len(j) - len(x | union(rows[i] for i in j))
                    for j in subsets(range(len(rows))))
        assert fixed == g - cost
        best = max(best, len(b) + fixed)
    assert best == len(rows + fresh) - rank(rows + fresh, s)
    return best


def triangles():
    # Two triangle records, an S-S-option, a double return blocker,
    # S-S-fresh and S-fresh-fresh triangles, and bare edges.
    w = [frozenset("abc"), frozenset("def")]
    s, t = frozenset("01234"), frozenset("uvw")
    edges = {frozenset(e) for e in
             "ab ac bc de df ef a0 b0 c1 c2 12 d3 e4 3u 3v uv 4w 0w 04 1u".split()}
    vertices = s | t | union(w)
    tri = [q for q in subsets(vertices) if len(q) == 3 and
           all(frozenset(e) in edges for e in combinations(q, 2))]
    conflicts = tri + [e for e in edges if not any(e < q for q in tri)]

    def safe(a):
        return not any(q <= a for q in conflicts)

    assert safe(s) and safe(t)
    assert all(any(frozenset(e) not in edges for e in combinations(q, 2))
               for q in combinations(vertices, 4))
    crossing = [list(product(q & s, q & t)) for q in conflicts if q <= s | t]
    assert any(len(q & t) == 2 and q <= s | t for q in tri)
    cases = 0
    for choices in product(*[[a for a in subsets(k) if a < k] for k in w]):
        menus = []
        for a in choices:
            blockers = [q & s for q in conflicts if q <= s | a and q & a]
            menus.append([[frozenset(picks)] * len(a) for picks in product(*blockers)])
        opt = 0
        for parts in product(*menus):
            for projected in product(*crossing):
                fresh = [frozenset(x for x, y in projected if y == v) for v in t]
                opt = max(opt, check_formula(sum(parts, []), fresh, s))
                cases += 1
        direct = max(len(u) + len(v) - len(s) for u in subsets(s | t)
                     for v in map(union, product(*[([a, set()]) for a in choices]))
                     if safe(u | v))
        assert opt == direct
    print("Triangle policies and projections:", cases)


def cycles(h):
    f = frozenset(range(h))
    s = f | frozenset(range(h, 3*h-1))
    a = [frozenset({i} | {h+j for j in (i-1, i) if 0 <= j < h-1})
         for i in range(h)]
    y = [frozenset([2*h-1+i]) for i in range(h)]
    z = [frozenset([i, (i+1) % h]) for i in range(h)]
    assert check_formula(a, z, s) == 1
    for x in subsets(f):
        assert len(x) + rank(a, s-x) - h == min(len(x), h-1)
    for b in subsets(f):
        x = union(z[i] for i in b)
        best = max(h - rank(list(rows), s-x)
                   for rows in product(*zip(a, y)))
        assert best == int(x == f)
        assert len(b) - len(x) + best <= int(b == f)
        left = f - x
        if all(z[i] & left for i in f-b):
            assert len(left) + len(b) <= h
            assert set(range(h)) - set(b) == {i for i in f if z[i] & left}


if __name__ == "__main__":
    triangles()
    rng = Random(151)
    for _ in range(200):
        s = frozenset(range(7))
        rows = [frozenset(x for x in s if rng.randrange(4) == 0) for _ in range(8)]
        check_formula(rows[:4], rows[4:], s)
    for h in range(3, 8):
        cycles(h)
    print("200 projected systems and cyclic modules h=3..7 passed")
