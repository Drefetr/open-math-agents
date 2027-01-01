"""Local tests for PrivateBanks. No Ramsey-number input."""
from itertools import product
from random import Random

from record_splits import conflicts, e, pairs, safe, rank

rng = Random(151)


def maxima(v, bad):
    # Branch on including a point, restricting its incident constraints.
    best = []

    def visit(left, chosen, constraints):
        if best and len(left)+len(chosen) < len(best[0]):
            return
        if not constraints:
            s = chosen | left
            if not best or len(s) > len(best[0]):
                best.clear()
            best.append(s)
            return
        count = dict.fromkeys(sorted(left), 0)
        for f in constraints:
            for x in f:
                count[x] += 1
        x = max(count, key=count.get)
        rest = left-{x}
        reduced = {f-{x} for f in constraints}
        if frozenset() not in reduced:
            visit(rest, chosen | {x}, reduced)
        visit(rest, chosen, {f for f in constraints if x not in f})

    visit(v, set(), bad)
    return best


def perfect(left, right, edges):
    mate = {}

    def augment(x, seen):
        for y in sorted(right-seen):
            if y in seen or e(x, y) not in edges:
                continue
            seen.add(y)
            if y not in mate or augment(mate[y], seen):
                mate[y] = x
                return True
        return False

    for x in sorted(left):
        assert augment(x, set())
    return {e(y, x) for y, x in mate.items()}


def record(s, t, p, q, bad):
    a, b = s-t, t-s
    source = {}
    for f in bad:
        if f <= s | t:
            l, r = sorted(f & a), sorted(f & b)
            x = p if p in f else rng.choice(l)
            y = q if q in f else rng.choice(r)
            source[e(x, y)] = f
    diff = perfect(a, b, source) ^ perfect(a-{p}, b-{q}, source)
    path = [p]
    while path[-1] != q:
        edge, = [f for f in diff if path[-1] in f]
        diff.remove(edge)
        path.append(next(iter(edge-{path[-1]})))
    assert len(path) >= 4 and len(path) % 2 == 0
    assert len(path) == len(set(path))
    u, v = path[1:3]
    assert u in b and v in a
    middle = source[e(u, v)]
    assert not middle & {p, q}
    reserved = source[e(p, u)] | middle | source[e(path[-2], q)]
    assert len(reserved) <= 8
    return reserved, (v, u), middle


def run(x, g, bad, tops):
    y = {x}
    d = {v for edge in g if x in edge for v in edge if v != x}
    bank, columns, spent = {}, [], []
    while True:
        live = [s for s in tops if not s & y]
        if not live:
            break
        d -= y
        assert all(d & s for s in live)
        for p in sorted(d):
            if all((d-{p}) & s for s in live):
                d.remove(p)
        options = sorted(tuple(sorted(f)) for f in pairs(d) if f not in g)
        if not options:
            break
        p, q = rng.choice(options)
        s, t = [rng.choice([s for s in live if d & s == {v}]) for v in (p, q)]
        hit, cols, mid = record(s, t, p, q, bad)
        assert not hit & y and any(e(v, x) not in g for v in mid)
        bank[p], bank[q] = s, t
        columns.extend(cols)
        y |= hit
        spent.append(mid)
    pivots = set(bank)
    for i, (p, s) in enumerate(bank.items()):
        assert s & pivots == {p}
        assert s & set(columns[:i+1]) == {columns[i]}
    assert all(not f & pivots for f in spent)
    return len(spent), sum(len(f) == 3 for f in spent)


def banks():
    total = triangles = multiple = 0
    for rep in range(45):
        v = set(range(20))
        order = list(pairs(sorted(v)))
        rng.shuffle(order)
        g = set()
        for f in order:
            if rng.random() > .36:
                continue
            x, y = sorted(f)
            common = {z for z in v-f if e(x, z) in g and e(y, z) in g}
            if (not common or rep % 2) and safe(common, g):
                g.add(f)
        bad = conflicts(v, g)
        tops = maxima(v, bad)
        for x in sorted(v):
            count, t = run(x, g, bad, tops)
            total += count
            triangles += t
            multiple += count >= 2
    # Symmetric control with enough distinct maxima for repeated reservations.
    v = set(range(13))
    g = {e(i, (i+d) % 13) for i in v for d in (1, 5)}
    tops = maxima(v, g)
    assert conflicts(v, g) == g
    for _ in range(3):
        for x in sorted(v):
            count, t = run(x, g, g, tops)
            total += count
            multiple += count >= 2
    assert multiple and triangles
    print(total, "records,", triangles, "middle triangles,", multiple, "multi-round runs")


def control(h):
    g = set()
    centre = "x"
    ports, slots, tips, priv, labels = (set() for _ in range(5))
    ids = range(h)
    for side in "ab":
        for i in ids:
            u = (side, i)
            w = ("w", u)
            priv.add(w)
            ports.add(u)
            g.update(pairs(["z", u, w]))
            if i < h-1:
                l, r = (side, "l", i), (side, "r", i)
                slots.update([l, r])
                g.update([e(l, r), e(l, u), e(r, (side, i+1))])
            if 0 < i < h-1:
                a, b = (side, "a", i), (side, "b", i)
                slots.update([a, b])
                g.update([e(a, b), e((side, "r", i-1), a), e(b, (side, "l", i))])
    for i, j in product(ids, repeat=2):
        t, p = ("t", i, j), ("p", i, j)
        tips.add(t)
        labels.add(p)
        g.update(pairs([("a", i), ("b", j), t]))
        g.update([e(t, p), e(centre, p)])
    v = set().union(*g)
    bad = conflicts(v, g)
    d = labels | {centre}
    top = priv | tips | {"z", centre} | {s for s in slots if s[1] in "la"}
    assert safe(top, bad)
    if h == 2:
        assert rank(v, bad) == len(top) and rank(v-d, bad) == len(top)-1
    assert all(f & (ports | slots) for f in bad if not f & d)
    for p in labels:
        _, i, j = p
        s = priv | (tips-{("t", i, j)}) | {p, ("a", i), ("b", j)}
        for side, k in (("a", i), ("b", j)):
            s.update((side, "l" if a < k else "r", a) for a in range(h-1))
            s.update((side, "a" if a <= k else "b", a) for a in range(1, h-1))
        assert len(s) == len(top) and s & d == {p}
        assert safe(s, bad) and safe(s | {centre}, bad-{e(p, centre)})
    print(h*h, "private erasures, exterior cover", len(ports | slots))


if __name__ == "__main__":
    banks()
    for size in (2, 3, 7, 12):
        control(size)
