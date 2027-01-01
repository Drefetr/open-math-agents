"""Finite checks for RecordForests. Standard library only."""
from itertools import combinations, product
from random import Random

from boundary_forests import partitions
from deficit_routes import subs
from layered_routes import direct


def crossing(pi, row):
    return int(not any(row <= set(a) for a in pi))


def pack(rng):
    n = rng.randint(2, 4)
    b = rng.randint(1, 2)
    rows = [set(rng.sample(range(n), rng.randint(1, n)))
            for _ in range(rng.randint(1, 6))]
    pts = set(range(n))

    def deficiency(pi):
        return b*(len(pi)-1)-sum(crossing(pi, s) for s in rows)

    def actual(a, rr):
        # The optimizer contracts the omitted label to its layer root.
        return direct([a-{min(a)}]*b, rr, [set() for _ in rr])

    parts = list(partitions(list(pts)))
    opt = max(map(deficiency, parts))
    assert actual(pts, rows) == opt
    for pi in parts:
        if deficiency(pi) == opt:
            for a in pi:
                pool = set(a)
                assert not actual(pool, [s for s in rows if s <= pool])


def reserved(t, base, options, out):
    # Recompute feasibility by direct forest optimization at each addition.
    b = 2
    layers = [t-{min(t)}]*b
    offers = []
    for x in sorted(out):
        for j in base[x]-{min(base[x])}:
            offers.append(({min(base[x]), j}, {x}))
    for j, ends in options:
        for x in ends:
            if j != min(base[x]):
                offers.append(({min(base[x]), j}, set(ends)))

    used, rows = set(), []
    for edge, support in offers:
        if used & support:
            continue
        new = rows+[edge]
        if direct(layers, new, [set() for _ in new]) == b*(len(t)-1)-len(new):
            rows = new
            used.update(support)
    parts = list(partitions(sorted(t)))
    def score(pi):
        return b*(len(pi)-1)-sum(crossing(pi, e) for e in rows), len(pi)
    pi = max(parts, key=score)
    assert all(not crossing(pi, edge) for edge, supp in offers if not supp & used)
    for raw in pi:
        a = set(raw)
        private = [e for e in rows if e <= a]
        assert not direct([a-{min(a)}]*b, private, [set() for _ in private])


def graph(rng):
    n = 7
    pts = set(range(n))
    edges = set()
    pairs = list(combinations(range(n), 2))
    rng.shuffle(pairs)
    for uv in pairs:
        if rng.random() < .53:
            edges.add(uv)
            if any(set(combinations(t, 2)) <= edges for t in combinations(range(n), 4)):
                edges.remove(uv)
    triangles = [set(t) for t in combinations(range(n), 3) if set(combinations(t, 2)) <= edges]
    bare = [set(e) for e in edges if not any(set(e) <= t for t in triangles)]
    safe = [a for a in subs(pts) if not any(t <= a for t in triangles+bare)]
    # A conditional maximum with one randomly weighted label, or all weights one.
    root = {rng.randrange(n)} if rng.randrange(2) else set()
    heavy = rng.choice(sorted(pts-root)) if root and rng.randrange(2) else None

    def weight(a):
        return len(a)+int(heavy in a)

    possible = [s for s in safe if root <= s]
    cap = max(map(weight, possible))
    t = rng.choice([s for s in possible if weight(s) == cap])-root
    out = pts-root-t
    out -= {x for x in out if any({r, x} == set(e) for r in root for e in edges)}
    base = {x: set() for x in out}
    options = []
    for f in triangles+bare:
        if f <= out | t and f & t and f & out:
            if len(f & out) == 1:
                base[next(iter(f & out))].update(f & t)
            else:
                options.append((next(iter(f & t)), sorted(f & out)))
    assert all(base.values())
    if t:
        reserved(t, base, options, out)
    if not options:
        return 0
    pi = rng.choice(list(partitions(sorted(t))))
    part = {v: i for i, a in enumerate(pi) for v in a}
    forced = {x for x in out if crossing(pi, base[x])}
    bad = [{x, y} for v, (x, y) in options if not {x, y} & forced
           and part[v] not in {part[next(iter(base[x]))], part[next(iter(base[y]))]}]
    price = len(forced)+min(len(s) for s in subs(out-forced) if all(s & e for e in bad))
    best = n
    for bits in product(range(2), repeat=len(options)):
        rows = {x: a.copy() for x, a in base.items()}
        for bit, (v, ends) in zip(bits, options):
            rows[ends[bit]].add(v)
        best = min(best, sum(crossing(pi, a) for a in rows.values()))
        for a in map(set, pi):
            private = a | {x for x in out if rows[x] <= a}
            for s in safe:
                if s <= private:
                    assert s | (t-a) | root in safe
                    assert weight(s) <= weight(a)
    assert price == best
    return 1


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(120):
        pack(rng)
    count = sum(graph(rng) for _ in range(260))
    assert count > 0
    print("120 forest comparisons and", count, "mixed triangle assignment checks passed.")
