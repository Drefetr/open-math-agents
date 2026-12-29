"""Positive witnesses, independent profile calculations and actual graph tests."""
from functools import cache
from itertools import combinations
from pathlib import Path
import re
import sys

if not __debug__:
    sys.exit("Run without -O")

# Row i is the hexadecimal mask of the neighbours BELOW i.
FIVE = """
0 0 2 1 0
a c 10 1
18a 1a4 12 83
235 1114 442 88c
8215 b908 10453 48c1
41a 109134 54261 a4888
"""
SEVEN = """
0 1 2 5
1 2 4 8
a1 92 34 48
8a1 4c2 914 348
4641 8c82 2834 1158
82821 cc482 11114 25248
88a821 948482 331114 424268
6482a21 8948482 a213114 1564248
"""
COLORS = {
    5: [0, 0, 1, 1, 2] + [3, 0, 1, 2]*5,
    7: [3, 0, 1, 2, 1, 3, 2, 0, 1, 2, 0, 3, 1, 3, 2, 0,
        1, 2, 0, 0, 3, 1, 2, 0, 2, 2, 0, 1, 1, 2, 0, 1],
}
# For the small witnesses give the full W masks, then each site's mask on W.
SMALL = {
    1: ([18, 33, 72, 132, 193, 194, 52, 56], [[22, 41, 74, 133]]),
    2: ([2, 1, 24, 36, 68, 72, 48], [[5, 25, 38, 74], [37, 50, 66, 73]]),
    3: ([2, 1, 8, 4, 32, 16], [[1, 6, 26, 42], [6, 17, 37, 40], [21, 25, 26, 36]]),
}


def bits(m):
    while m:
        x = m & -m
        yield x.bit_length()-1
        m ^= x


def graph(n, edges):
    adj = [0]*n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and not adj[u] >> v & 1
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


@cache
def witness(t):
    if t in SMALL:
        body, groups = SMALL[t]
        w = len(body)
        rows = sum(groups, [])
        edges = [(i, j) for i, r in enumerate(body) for j in bits(r) if j < i]
        edges += [(i+w, j) for i, r in enumerate(rows) for j in bits(r)]
        edges += [(i+w, j+w) for i, j in combinations(range(4*t), 2)
                  if i//4 != j//4 and not rows[i] & rows[j]]
        g = graph(w+4*t, edges)
        assert [r & ((1 << w)-1) for r in g] == body + rows
        return g, w
    w, data = (5, FIVE) if t <= 5 else (4, SEVEN)
    masks = [int(x, 16) for x in data.split()][:w+4*t]
    assert len(masks) == w+4*t
    assert all(0 <= x < 1 << i for i, x in enumerate(masks))
    return graph(len(masks), ((i, j) for i, x in enumerate(masks) for j in bits(x))), w


def alpha_function(g):
    @cache
    def alpha(m):
        if not m:
            return 0
        i = max(bits(m), key=lambda v: (g[v] & m).bit_count())
        r = m ^ (1 << i)
        return max(alpha(r), 1+alpha(r & ~g[i]))
    return alpha


def verify(g, w, t, sizes, budget, palette=None):
    """Induced alpha by branching, cross-checked by increasing independent lists."""
    index = [0]*w + [1 << i for i, k in enumerate(sizes) for _ in range(k)]
    assert len(index) == len(g) and len(sizes) == t
    for u, ns in enumerate(g):
        for v in bits(ns):
            assert g[v] >> u & 1 and not ns & g[v]
            assert not index[u] & index[v]
            if palette:
                assert palette[u] == 3 or palette[u] != palette[v]
    modes = [(None, budget)] if not palette else [(None, 3), (0, 2), (1, 2), (2, 2), (3, 1)]
    alpha = alpha_function(g)
    for c, b in modes:
        permitted = [i for i in range(len(g)) if c is None or palette[i] in (3, c)]
        opt = [0]*(1 << t)

        def extend(avail, used, count):
            opt[used] = max(opt[used], count)
            for pos, x in enumerate(avail):
                extend([v for v in avail[pos+1:] if not g[x] >> v & 1], used | index[x], count+1)

        extend(permitted, 0, 0)
        for k in range(1 << t):
            live = sum(1 << i for i in permitted if index[i] & ~k == 0)
            a = alpha(live)
            assert a == max(m for j, m in enumerate(opt) if j & ~k == 0)
            assert a <= b + k.bit_count(), (t, c, k, a)
            if c is None and 4 <= t <= 5:
                assert a == 3 + k.bit_count()
    print(f"t={t} n={len(g)} e={sum(x.bit_count() for x in g)//2} "
          f"gain={len(g)-t} profiles={len(modes)*(1 << t)}")


def baseline():
    # Rebuild 93's four triples, then append a disjoint edge to W.
    def p(a, b):
        return 7+3*a+(b % 2)

    def s(a):
        return 6+3*a

    e = [(0, 1), (2, 3), (4, 5)]
    for a in range(4):
        e.append((a, s(a)))
        for b in range(4):
            if a//2 != b//2:
                e.extend([(a ^ 1, p(a, b)), (b, p(a, b)), (s(a), p(b, a ^ 1))])
                if a < b:
                    e.append((p(a, b), p(b, a)))
            elif a < b:
                e.append((s(a), s(b)))
                e.extend((p(a, d), p(b, d ^ 1)) for d in range(4) if d//2 != a//2)
    verify(graph(18, e), 6, 4, [3]*4, 3)
    g = graph(16, ((4*i+a, 4*j+(a+1) % 4)
                   for i, j in combinations(range(4), 2) for a in range(4)))
    assert all(not g[x] & 0x5555 for x in bits(0x5555))
    print("shift violation", list(bits(0x5555)))


def sites():
    doc = Path(__file__).with_name("README.md").read_text()
    tables = [part.split("~~~")[0] for part in doc.split("~~~text")[1:]]
    assert tables[0].split() == FIVE.split() and tables[1].split() == SEVEN.split()
    for line in tables[2].strip().splitlines():
        t, *colors = line.split()
        assert list(map(int, "".join(colors))) == COLORS[int(t)]
    for t, (body, groups) in SMALL.items():
        w_text = " ".join(map(str, body))
        g_text = " / ".join(" ".join(map(str, row)) for row in groups)
        assert f"| {t} | {w_text} | {g_text} |" in doc
    for t in range(1, 8):
        g, w = witness(t)
        verify(g, w, t, [4]*t, 3, COLORS.get(t))
    src = Path(__file__).with_name("Round100.lean").read_text()
    rows = re.findall(r"^  \| (\d+) => (\d+)$", src, re.M)
    assert [(int(i), int(r)) for i, r in rows] == list(enumerate(witness(5)[0]))
    print("Lean row masks agree")
    baseline()


def pairs(g):
    return {(x, y) for x, ns in enumerate(g) for y in bits(ns) if x < y}


def mark(g):
    return {(x, y) for x, y in pairs(g) if g[x] & g[y]}


def safe(g, m):
    for x in bits(m):
        for y in bits(g[x] & m):
            both = g[x] & g[y]
            if not both or both & m:
                return False
    return True


def no_four(g):
    for x, y in pairs(g):
        both = g[x] & g[y]
        assert not any(g[z] & both for z in bits(both))


def subsets(m):
    i = m
    while True:
        yield i
        if i == 0:
            break
        i = (i-1) & m


def build(old, retained, surviving, selected=None):
    """Roots 0..3. Erased labels are off the live mask."""
    sites, w = witness(4)
    n = len(old)
    rows = [old[i] & retained for i in range(4)]
    if selected is not None:
        assert all(not new & ~prev for new, prev in zip(selected, rows))
        rows = selected
    assert sum(r.bit_count() for r in rows) == (rows[0] | rows[1] | rows[2] | rows[3]).bit_count()
    site_edges = [(n+a, n+b) for a, b in pairs(sites) if surviving >> a & surviving >> b & 1]
    old_edges = [(a, b) for a, b in pairs(old) if retained >> a & retained >> b & 1]
    spokes = [(v, n+u) for u in bits(surviving) if u >= w for v in bits(rows[(u-w)//4])]
    out = graph(n+21, old_edges + site_edges + spokes)
    no_four(out)
    body = graph(n, old_edges)
    predicted = mark(body)
    loads = []
    for i, r in enumerate(rows):
        internal = {(a, b) for a, b in old_edges if r >> a & r >> b & 1}
        active = {v for e in internal for v in e}
        copies = list(bits(surviving & (15 << (w+4*i))))
        if copies:
            predicted |= internal
        predicted.update((v, n+u) for u in copies for v in active)
        loads.append(len(active))
    assert predicted == mark(out)
    return out, loads


def restore(old, retained, selected=None):
    sites, w = witness(4)
    n = len(old)
    full = (1 << 21)-1
    out, loads = build(old, retained, full, selected)
    alpha = alpha_function(sites)
    before = max(s.bit_count() for s in range(1 << n) if safe(old, s))
    after = 0
    for s in subsets(retained):
        if not safe(out, s):
            continue
        assert safe(old, s)
        free = sum(1 << i for i in range(21) if safe(out, s | (1 << (n+i))))
        groups = sum(1 << i for i in range(4) if (15 << (w+4*i)) & free)
        assert safe(old, s | groups)
        after = max(after, s.bit_count()+alpha(free))
    assert after <= before+3
    return before, after, loads


def host_tests():
    # All labelled graphs with P fixed. Relabelling covers every four-set.
    valid = marked = 0
    possible = list(combinations(range(6), 2))
    for mask in range(1 << 15):
        g = graph(6, (possible[i] for i in bits(mask)))
        if any(all(g[x] >> y & 1 for x, y in combinations(v, 2))
               for v in combinations(range(6), 4)) or not safe(g, 15):
            continue
        t = sum(1 << i for i in (4, 5) if (g[i] & 15).bit_count() <= 1)
        _, _, loads = restore(g, t)
        valid += 1
        marked += int(any(loads))
    assert (valid, marked) == (4614, 4)
    print("six labels", valid, "with marked spokes", marked)

    # A safe P with an edge, three shared labels (4,5,6), and four marked rows.
    # Edge 7-9 loses its sole witness 4. Each private row has one edge.
    e = [(0, 1), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 6),
         (4, 7), (4, 9), (7, 9)]
    for i in range(4):
        e.extend(combinations([i, 7+2*i, 8+2*i], 2))
    old = graph(15, e)
    no_four(old)
    assert safe(old, 15) and all((old[v] & 15).bit_count() == 2 for v in (4, 5, 6))
    retained = ((1 << 8)-1) << 7
    a, b, loads = restore(old, retained)
    assert loads == [2]*4
    full = (1 << 21)-1
    new, _ = build(old, retained, full)
    assert (7, 9) in mark(old) and (7, 9) not in mark(new)
    assert len(mark(new)) == 36
    print("shared=3", "cap", a, b, "marks", len(mark(old)), len(mark(new)))

    # All trims through size four, including erasing the last copy.
    best = [100]*5
    formula = [100]*5
    tests = 0
    for s in range(5):
        for d in range(s+1):
            for lost in combinations(bits(retained), d):
                keep = retained ^ sum(1 << x for x in lost)
                whole, loads = build(old, keep, full)
                for removed in combinations(range(21), s-d):
                    live = full ^ sum(1 << x for x in removed)
                    out, _ = build(old, keep, live)
                    best[s] = min(best[s], len(mark(out)))
                    tests += 1
                if s <= 3:
                    formula[s] = min(formula[s], len(mark(whole))-(s-d)*max(loads))
    assert formula[:4] == best[:4] and tests == 27841
    print("trims", tests, "best marks", best)


def component_test():
    # Root 0 sees a pentagon with one private old witness for every edge.
    # Root 1 sees a separate pair. Deleting witness 9 changes the cover test.
    e = [(0, v) for v in range(4, 9)] + [(1, 14), (1, 15), (14, 15)]
    for i in range(5):
        e.extend(combinations([4+i, 4+(i+1) % 5, 9+i], 2))
    g = graph(16, e)
    no_four(g)
    for delete in (0, 1 << 9):
        keep = 0xfff0 ^ delete
        old = graph(16, [(a, b) for a, b in e if keep >> a & keep >> b & 1])
        marks = mark(old)
        selected = []
        for i in range(4):
            row = g[i] & keep
            must = {(x, y) for x, y in marks if row >> x & row >> y & 1}
            covers = [q for q in subsets(row)
                      if all(not old[x] & q for x in bits(q))
                      and all(q >> x & 1 or q >> y & 1 for x, y in must)]
            selected.append(max(covers, key=int.bit_count) if covers else row)
        a, b, loads = restore(g, keep, selected)
        assert loads == ([0]*4 if delete else [5, 0, 0, 0])
        print("pentagon", "old witnesses", 4 if delete else 5, "cap", a, b, "loads", loads)


if __name__ == "__main__":
    sites()
    host_tests()
    component_test()
