"""Regression controls for Merge.md. Run with Python 3.11+ without -O."""
from dataclasses import dataclass
from functools import cache
from itertools import combinations

if not __debug__:
    raise RuntimeError("enable assertions")


class Graph:
    def __init__(self, n=0):
        self.adj = [set() for _ in range(n)]

    def __len__(self):
        return len(self.adj)

    def vertex(self, row=()):
        v = len(self)
        self.adj.append(set())
        for u in row:
            self.edge(v, u)
        return v

    def edge(self, x, y):
        assert x != y and y not in self.adj[x]
        self.adj[x].add(y)
        self.adj[y].add(x)

    def retain(self, old, omit):
        label = {v: self.vertex() for v in range(len(old)) if v not in omit}
        for x in label:
            for y in old.adj[x]:
                if x < y and y in label:
                    self.edge(label[x], label[y])
        return lambda row: {label[x] for x in row}

    def independent(self, row):
        return all(self.adj[v].isdisjoint(row) for v in row)

    def verify(self):
        assert all(self.independent(row) for row in self.adj)

    def alpha(self):
        # Independent ordered extension, and separately include/exclude.
        def extend(row):
            available = set(row)
            best = 0
            while available:
                x = available.pop()
                best = max(best, 1 + extend(available - self.adj[x]))
            return best

        @cache
        def split(row):
            if not row:
                return 0
            v = max(row, key=lambda x: len(self.adj[x] & row))
            tail = row - {v}
            return max(split(tail), 1 + split(tail - self.adj[v]))

        vertices = frozenset(range(len(self)))
        a = extend(vertices)
        assert a == split(vertices)
        return a


@dataclass
class Prepared:
    g: Graph
    q: int
    ends: list
    special: tuple
    zones: list
    anchors: set

    def rows(self):
        l, d, h, k, t, w, r, s, u, v = self.zones
        return [(l | t | u, d | w | v, r | h, s | k), (l | h | w, d | k | t, r, s)]

    def check(self):
        g = self.g
        g.verify()
        ends = set(self.ends)
        r, s = self.special
        assert len(ends) == 4 and len(self.anchors) == self.q - 2
        assert not ends & self.anchors and g.independent(self.anchors)
        assert r in self.zones[4] and s in self.zones[5] and s in g.adj[r]
        assert not ends & set.union(*self.zones)
        assert all(not a & b for a, b in combinations(self.zones, 2))
        rows = self.rows()
        assert g.adj[r] - ends - {s} == rows[0][2]
        assert g.adj[s] - ends - {r} == rows[0][3]
        for i, row in enumerate(rows):
            assert all(g.independent(x) for x in row)
            for j, contact in enumerate(row[:2]):
                u = self.ends[2*i+j]
                assert g.adj[u] & ends == {self.ends[2*i+1-j]}
                assert g.adj[u] - ends == contact
                assert contact.isdisjoint(self.anchors)
                assert g.adj[u] & {r, s} == {self.special[i ^ j]}
        return self


def input_graph(q):
    # Edge 01 on K2 or on the 8-cycle with antipodes, witnesses 4,5.
    if q == 1:
        g = Graph(2)
        g.edge(0, 1)
        return g, [], (set(), set())
    assert q == 3
    g = Graph(8)
    for v in range(8):
        g.edge(v, (v+1) % 8)
        if v < 4:
            g.edge(v, v+4)
    g.verify()
    assert g.alpha() == 3
    t = {3, 6}
    return g, sorted(t), (g.adj[4] & t, g.adj[5] & t)


def promote():
    old, anchors, (rr, ss) = input_graph(3)
    g = Graph()
    f = g.retain(old, {0, 1})
    l, d = (f(old.adj[i] - {0, 1}) for i in range(2))
    r, s = g.vertex(f(rr)), g.vertex(f(ss))
    g.edge(r, s)
    ends = [g.vertex(row) for row in (l | {r}, d | {s}, l | {s}, d | {r})]
    g.edge(*ends[:2])
    g.edge(*ends[2:])
    return Prepared(g, 4, ends, (r, s),
                    [l, d, set(), set(), {r}, {s}, f(rr), f(ss), set(), set()], f(anchors)).check()


LOCAL = [(0,1), (0,2), (0,5), (1,3), (1,4), (2,3), (4,5)]
CROSS = [(0,3), (1,2), (2,0), (3,1)]


def merge(p, q, double):
    g = Graph()
    if double:
        a, b = p.g, q.g
        ea, eb = p.ends, q.ends
        x, y = sorted(p.anchors), sorted(q.anchors, reverse=True)
        l, d, h, k, t, w, rr, ss, only_l, only_d = q.zones
        cap = p.q + q.q
        right = q.rows()
    else:
        a, x, _ = input_graph(p)
        b, y, (rr, ss) = input_graph(q)
        ea = eb = [0, 1]
        l, d = (b.adj[i] - {0, 1} for i in range(2))
        cap = p + q
        right = [(l, d, rr, ss)]
    assert len(x) <= len(y)
    f = g.retain(a, ea)
    z = g.retain(b, eb)
    pairs = list(zip(x, y))
    copies = set()
    for u, v in pairs:
        g.edge(*f([u]), *z([v]))
        copies.add(g.vertex(f(a.adj[u]) | z(b.adj[v])))
    xr = f({u for u, v in pairs if v in rr})
    xs = f({u for u, v in pairs if v in ss})
    sites = []
    for i, (li, di, ri, si) in enumerate(right):
        ai, bi = (f(a.adj[j] - set(ea)) for j in ea[2*i:2*i+2])
        if i == 0:
            a0, b0 = ai, bi
        sites.append([g.vertex(row) for row in
                      [ai | z(ri), bi | z(si), xs | z(li), xr | z(di),
                       ai | z(li), bi | z(di)]])
        for u, v in LOCAL:
            g.edge(sites[i][u], sites[i][v])
    r, s = sites[0][:2]
    anchors = z(y) | copies
    if double:
        for u, v in CROSS:
            g.edge(sites[0][u], sites[1][v])
        ends = sites[0][2:4] + sites[1][2:4]
        zones = [z(l) | xs | {sites[1][0]}, z(d) | xr | {sites[1][1]},
                 z(h), z(k), z(t) | {r}, z(w) | {s},
                 z(rr) | a0 | {sites[0][5]}, z(ss) | b0 | {sites[0][4]},
                 z(only_l), z(only_d)]
        anchors.update([sites[0][4], sites[1][4]])
        gain = p.q + 2
    else:
        ends = sites[0][2:]
        zones = [z(l), z(d), a0, b0, {r}, {s}, z(rr), z(ss), xs, xr]
        gain = p + 1
    assert len(g) == len(a) + len(b) + gain
    return Prepared(g, cap, ends, (r, s), zones, anchors).check()


def site_checks():
    edges = LOCAL + [(a+6, b+6) for a, b in LOCAL] + [(a,b+6) for a,b in CROSS]
    hist = [0]*13
    for mask in range(1 << 12):
        x = {i for i in range(12) if (mask >> i) & 1}
        if any({a,b} <= x for a,b in edges):
            continue
        hist[len(x)] += 1
        triples = 0
        for i in range(2):
            c = {v-6*i for v in x if v//6 == i}
            t = int(c in ({0,3,4}, {1,2,5}))
            if t:
                other = {v % 6 for v in x if v//6 != i}
                need = len(other) > int(bool(other & {0,1,4,5}))
                want_l = (0 in c) == (i == 0)
                assert not need or (other & ({2,4} if want_l else {3,5}))
            triples += t
            assert len(c) <= bool(c - {2,3}) + bool(c - {0,1}) + t
        assert triples <= 1
    assert hist == [1,12,48,80,56,12] + [0]*7
    print("site counts", hist[:6])


def benchmark():
    # 63 §2 plus the coupled merge of 65, no spare ranks on the named leaves.
    # Include coupled moves even in L, giving the old benchmark that option.
    lo = [0,2,5,8,13]
    hi = lo.copy()
    for c in range(5,45):
        vals = [lo[-1]+4]
        if c == 8:
            vals.append(35)
        if c >= 6:
            vals.append(lo[c-3]+13)
        for p in range(1,c//2+1):
            if c-p >= 3:
                vals.append(lo[p]+lo[c-p]+p+1)
            if 3 <= p <= c-p-2:
                vals.append(lo[p]+lo[c-p-2]+p+11)
        lo.append(max(vals))
        u = hi[-1]+c+1
        hi.append(u - (u % 2)*(c % 2))
    old = [0]
    for i in range(1,5):
        vals = [lo[11*i]-i*hi[11]] + ([0] if i == 1 else [])
        for j in range(1,i//2+1):
            p, q = 11*j, 11*(i-j)
            vals.append(old[j]+old[i-j]+max(p+1, lo[p+q]-hi[p]-hi[q]))
        old.append(max(vals))
    print("63+65 equal 11", old[1:], "four-leaf gain", 4*11+4)
    assert old[4] == 47
    for k in (2,4,8,16):
        base = k+1+sum(11*w-2*max(w-3,0) for w in map(int.bit_count, range(k)))
        print(k, base, base+k//2-1+(k>=5))


def main():
    site_checks()
    first = [promote(), merge(1,3,False), merge(3,3,False)]
    graphs = first + [merge(a,b,True) for i,a in enumerate(first) for b in first[i:]]
    for e in graphs:
        assert e.g.alpha() == e.q
        print("checked order and alpha", len(e.g), e.q)
    a, b = graphs[3], graphs[-1]
    for _ in range(4):
        a, b = merge(a,b,True), merge(b,b,True)
        print("structure only", (len(a.g),a.q), (len(b.g),b.q))
    benchmark()


if __name__ == "__main__":
    main()
