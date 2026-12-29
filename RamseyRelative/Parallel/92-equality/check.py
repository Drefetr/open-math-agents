"""Finite controls. Run with python3 -B and assertions enabled."""
from itertools import combinations, permutations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("enable assertions")


class Graph:
    def __init__(self):
        self.g = []

    def join(self, u, v):
        assert u != v and v not in self.g[u]
        self.g[u].add(v)
        self.g[v].add(u)

    def add(self, row=()):
        i = len(self.g)
        self.g.append(set())
        for j in row:
            self.join(i, j)
        return i

    def check(self):
        for v, row in enumerate(self.g):
            for w in row:
                assert v in self.g[w] and row.isdisjoint(self.g[w])

    def grow(self, remaining):
        # Unique least element, in increasing order.
        yield ()
        for i in remaining:
            for tail in self.grow({j for j in remaining if j > i} - self.g[i]):
                yield (i,) + tail

    def sub(self, vertices):
        # A different recursion counts by size, branching on a high degree point.
        if not vertices:
            return Counter({0: 1})
        i = max(vertices, key=lambda v: len(self.g[v] & vertices))
        vs = vertices - {i}
        c = self.sub(vs)
        for k, n in self.sub(vs - self.g[i]).items():
            c[k+1] += n
        return c

    def counts(self):
        self.check()
        vertices = set(range(len(self.g)))
        a = Counter(map(len, self.grow(vertices)))
        assert a == self.sub(vertices)
        return a


def read(table):
    g = Graph()
    g.g = [{int(x, 16) for x in s} for s in table.split()]
    g.check()
    return g


def sets(g):
    a = set(g.grow(set(range(len(g.g)))))
    # Cross-check by pair tests over every subset. Retain the actual masks.
    b = set()
    for m in range(1 << len(g.g)):
        t = tuple(i for i in range(len(g.g)) if m & (1 << i))
        if all(j not in g.g[i] for i, j in combinations(t, 2)):
            b.add(t)
    assert a == b
    print(len(g.g), "sites", *[g.counts()[i] for i in range(max(map(len, a))+1)])
    return a


six = "125 034 03 12 15 04"
cross = [(0, 3), (1, 2), (2, 0), (3, 1)]


def doubles():
    g = read(six)
    g.g += [{j+6 for j in row} for row in read(six).g]
    for i, j in cross:
        g.join(i, j+6)
    masks = sets(g)
    expected = {"24": {"", "0", "1", "3", "5", "03", "15", "35"},
                "35": {"", "0", "1", "2", "4", "04", "12", "24"}}
    for bans in product(expected, repeat=2):
        hit = tuple(i + 6*k for k, ban in enumerate(bans) for i in map(int, ban))
        assert hit in masks
        alive = set()
        for F in masks:
            if set(F).isdisjoint(hit):
                alive.add(tuple("".join(str(i % 6) for i in F if i//6 == k) for k in (0, 1)))
        legal = {(a,b) for a,b in product(*(expected[s] for s in bans))
                 if all(str(i) not in a or str(j) not in b for i,j in cross)}
        assert alive == legal
        reduced = {(a,b) for a,b in alive if a not in ("4","5") and b not in ("4","5")}
        print(*bans, len(alive), "after removing surplus singletons", len(reduced))


def witnesses():
    p = "BS US AR WC VT AD AT BD UC BC WD".split()
    g = read("356A 3469A 349A 0127 1258 049 017 368 47A 125 0128")
    pairs = ["UR", "VS", "WT"]
    for i, (a,b) in enumerate(p):
        assert a in "ABUVW" and b in "CDRST" and a+b not in pairs
        assert all(a != p[j][0] and b != p[j][1] for j in g.g[i])
    bad = []
    for f in sets(g):
        w = set("".join(p[i] for i in f))
        e = sum(bool(set(x) & w) for x in ("AB", "CD"))
        h = sum(set(x) <= w for x in ("AB", "CD"))
        d = sum(set(x) <= w for x in pairs)
        if len(f) > 1 + e + min(h, d):
            bad.append(f)
    assert bad == [(3,4,6,9,10)]
    # Independently assign an actual direction to each additional request.
    exceptional = []
    for f in g.grow(set(range(11))):
        left = {p[i][0] for i in f}
        right = {p[i][1] for i in f}
        options = []
        for own, other, ends, src, dst in [(left,right,"AB","UVW","RST"),
                                           (right,left,"CD","RST","UVW")]:
            o = [(0,None)]
            if own.intersection(ends):
                o.append((1,None))
            if own.issuperset(ends):
                for i,(a,b) in enumerate(zip(src,dst)):
                    if a in own and b in other:
                        o.append((2,i))
            options.append(o)
        if not any(l+r+1 >= len(f) and (i is None or i != j)
                   for (l,i),(r,j) in product(*options)):
            exceptional.append(f)
    assert exceptional == bad
    print("sole exception", "".join(format(i,"X") for i in bad[0]))


def actual():
    # P = three disjoint edges. The third is exposed, so A=B=empty.
    # The old left vertices are 0..3. Right exterior is 2..7 of C8 plus
    # antipodes, shifted by two. Expose 01 with witnesses 4,5 as in 65.
    count = Counter()
    for x0, x1, y in product((0,1), (2,3), permutations([5,8])):
        h = Graph()
        for _ in range(10):
            h.add()
        for i,j in [(0,1),(2,3),(4,8),(5,9)] + [(i,i+1) for i in range(4,9)]:
            h.join(i,j)
        x = (x0,x1)
        fs = []
        for i,j in zip(x,y):
            fs.append(h.add(h.g[i] | h.g[j]))
            h.join(i,j)
        C, D = {6,9}, {4,7}
        rows = [{5}, {8}, C | {x[y.index(8)]}, D | {x[y.index(5)]}, C, D]
        z = [h.add(r) for r in rows]
        for i,row in enumerate(read(six).g):
            for j in row:
                if i < j:
                    h.join(z[i],z[j])
        assert max(h.counts()) == 6
        hit = C | set(z[2:])
        assert max(h.sub(set(range(18))-hit)) <= 5
        triple = []
        for r in ({1,2}, {3}, {0,2}):
            triple.append(h.add(r | {f for f,i in zip(fs,x) if i in r}))
        for r in ({z[2],z[4]}, C | {z[3],z[5]}):
            h.add(r | set(triple))
        a = h.counts()
        assert len(h.g) == 23 and max(a) <= 7
        count[max(a)] += 1
    print("23 vertices, independence histogram", sorted(count.items()))


if __name__ == "__main__":
    doubles()
    witnesses()
    actual()
