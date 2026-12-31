"""Exact local elimination and symbolic-size controls for UniversalPaths.md."""
from fractions import Fraction
from itertools import combinations, product


def subsets(s):
    s = tuple(s)
    for i in range(len(s)+1):
        for z in combinations(s, i):
            yield frozenset(z)


def check(levels, tuples):
    sources, terminals = set(levels[0]), set(levels[-1])
    members = set().union(*levels)
    p = {x: "p"+x for x in members-terminals}
    a = {x: "a"+x for x in sources}
    base = set(p.values()) | set(a.values()) | {"t"}
    n = {x: {p[x], a[x]} for x in sources}
    for prev, level in zip(levels, levels[1:]):
        for x in level:
            n[x] = {p[y] for y in prev} | {p.get(x, "t")}
    patterns = []
    for j, e in enumerate(tuples):
        free = base - {a[e[0]]} - {p[x] for x in e[:-1]}
        fill = {f"F{j}:{z}": {z} for z in free}
        n.update(fill)
        patterns.append(set(e) | fill.keys())
    # Private gate optimization. If u is absent in an active optimum,
    # v is selected and has no other base neighbour.
    for left, right in product(range(2), repeat=2):
        opt = [(u, v) for u, v in product(range(2), repeat=2)
               if not (left*u or u*v or right*v)]
        assert max(u+v for u, v in opt) == 1-left*right
        assert all(u or v for u, v in opt if not left*right and u+v == 1)
    bad = {frozenset(pair) for pair in combinations(n, 2)
           if not any(set(pair) <= pat for pat in patterns)}
    # Removing an incompatible endpoint costs at most two and saves three.
    # Check the exact score on all compatible subfamilies by branching.
    def branch(s, rest):
        yield s
        while rest:
            x = rest.pop()
            yield from branch(s | {x}, [y for y in rest if {x, y} not in bad])

    found = set()
    scores = {}
    for s in branch(frozenset(), list(n)):
        omitted = set().union(*(n[x] for x in s))
        score = len(s)-len(omitted)
        key = s & members
        scores[key] = max(score, scores.get(key, -len(base)))
        assert score <= 0
        if score+len(s & sources) <= 0:
            continue
        assert score == 0
        labels = sorted(s-terminals)
        options = [list(combinations(n[x], 1+int(x in sources))) for x in labels]
        owners = [dict(zip(labels, z)) for z in product(*options)
                  if len(set().union(*z)) == sum(map(len, z))]
        assert len(owners) == 1
        path = [next(iter(s & sources))]
        while path[-1] not in terminals:
            x = path[-1]
            step, = [(t, y) for t in owners[0][x] for y in s-{x} if t in n[y]]
            assert step[0] == p[x] and step[1] not in path
            path.append(step[1])
        assert set(path) == key
        found.add(tuple(path))
    assert found == set(map(tuple, tuples))
    for B in subsets(sources):
        for Z in subsets(members-sources):
            rank = max(v+len(s & B) for s, v in scores.items() if not s & Z)
            assert rank == int(any(e[0] in B and not Z.intersection(e) for e in tuples))


def field(p, b):
    levels = [[f"{i}.{j}" for j in range(b if i == 0 else p)] for i in range(p+1)]
    paths = [tuple(levels[i][(a*i+c) % p] for i in range(p))+(levels[-1][a],)
             for a in range(p) for c in range(b)]
    assert all(set(e).intersection(f) for e, f in combinations(paths, 2))
    later = set().union(*levels[1:])
    for B in subsets(levels[0]):
        out = [e for e in paths if e[0] in B]
        assert len(out) == p*len(B)
        assert all(sum(y in e for e in out) == len(B) for y in later)
    for Z in combinations(later, p-b):
        live = [e for e in paths if not set(Z).intersection(e)]
        count = {x: sum(e[0] == x for e in live) for x in levels[0]}
        assert min(count.values()) >= b
        for y in later:
            assert sum(Fraction(1, count[e[0]]) for e in live if y in e) <= 1
    return levels, paths


if __name__ == "__main__":
    def adjacent(i, j):
        return (i-j) % 8 in (1, 4, 7)
    assert not any(all(adjacent(i, j) for i, j in combinations(z, 2))
                   for z in combinations(range(8), 3))
    assert max(len(z) for z in subsets(range(8))
               if not any(adjacent(i, j) for i, j in combinations(z, 2))) == 3
    check(["AB", "XY"], ["AX", "BY", "AY"])
    check(["AB", "L", "XY"], ["ALX", "BLY"])
    check(*field(2, 2))
    check(*field(3, 2))
    field(5, 3)
    print("Adaptive paths, original cap changes and simultaneous withdrawals passed.")
