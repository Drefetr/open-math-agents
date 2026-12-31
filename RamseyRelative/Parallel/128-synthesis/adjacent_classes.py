"""Adjacent-class decoder. The input graph stays fixed for every projection."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers


class Decoder:
    """Classes are adjacent pairs and at most one singleton. None is reserved."""
    def __init__(self, classes, g):
        self.classes = tuple(map(tuple, classes))
        v = set().union(*self.classes)
        if (None in v or len(v) != sum(map(len, self.classes))
                or any(len(q) not in (1, 2) for q in self.classes)
                or sum(len(q) == 1 for q in self.classes) > 1
                or any(len(q) == 2 and frozenset(q) not in g for q in self.classes)
                or any(len(e) != 2 or not e <= v for e in g)):
            raise ValueError("invalid graph or matching")
        self.idx = {x: i for i,q in enumerate(self.classes) for x in q}
        self.mate = {}
        self.single = None
        for q in self.classes:
            a, b = q if len(q) == 2 else (q[0], None)
            self.mate[a], self.mate[b] = b, a
            if b is None:
                self.single = a
        self.bans = conflicts(v, g)
        self.bare = {e for e in self.bans if len(e) == 2}
        self.tri = {q for q in self.bans if len(q) == 3 and
                    len({self.idx[x] for x in q}) == 3}

    def solve(self, selected, avoid_triangles=True):
        """Return representatives, or None. Use False for H-admissibility."""
        v = {a for i in selected for a in self.classes[i]}
        reach = {a: {a} for a in v}
        if self.single in v:
            reach[None] = {None}
        for e in self.bare:
            x,y = e
            if e <= v and self.idx[x] != self.idx[y]:
                reach[x].add(self.mate[y])
                reach[y].add(self.mate[x])
        for z in reach:
            for x in reach:
                if z in reach[x]:
                    reach[x].update(reach[z])
        if any(self.mate[x] in reach[x] and x in reach[self.mate[x]] for x in v):
            return None
        def ok(s):
            return not any(self.mate[x] in s for x in s)
        req = reach[self.single] if self.single in v else set()
        if not ok(req):
            return None
        active = [q for q in self.tri if q <= v] if avoid_triangles else []
        def visit(j, forced):
            if j == len(active):
                for x in v:
                    if x not in forced and self.mate[x] not in forced:
                        s = forced | reach[x]
                        forced = s if ok(s) else forced | reach[self.mate[x]]
                        assert ok(forced)
                return frozenset(forced)
            for x in active[j]:
                s = forced | reach[self.mate[x]]
                if ok(s):
                    result = visit(j+1, s)
                    if result is not None:
                        return result
            return None
        return visit(0, req)


def verify_three(single):
    parts = [(0,1),(2,3),(4,) if single else (4,5)]
    v = set().union(*parts)
    fixed = {frozenset(q) for q in parts if len(q) == 2}
    free = {edge(*p) for p in combinations(v,2)}-fixed
    count = blocked = 0
    for extra in powers(free):
        g = fixed | extra
        if any(all(edge(*p) in g for p in combinations(s,2)) for s in combinations(v,4)):
            continue
        d = Decoder(parts, g)
        rows = [set(r) for r in product(*parts)]
        obstruction = single and any(
            {edge(4,x),edge(4,y),edge(d.mate[x],d.mate[y])} <= d.bare
            for x,y in product(parts[0],parts[1]))
        for bare_only in [True, False]:
            bans = d.bare if bare_only else d.bans
            good = [r for r in rows if not any(q <= r for q in bans)]
            found = d.solve(range(3), not bare_only)
            assert bool(good) == (not obstruction)
            assert (found in good) if good else (found is None)
        count += 1
        blocked += obstruction
    print("singleton", single, "graphs", count, "inadmissible triples", blocked)


def rings(t):
    parts = [(i,3+i) for i in range(3)]
    g = {edge(*p) for p in combinations(range(3), 2)}
    for i in range(3):
        g.add(edge(i,3+i))
        start = 6+2*i*t
        ring = [3+i]+list(range(start,start+2*t))
        g.update(edge(a,b) for a,b in zip(ring, ring[1:]+ring[:1]))
        parts += list(zip(ring[1::2], ring[2::2]))
    d = Decoder(parts, g)
    full = set(range(len(parts)))
    assert d.solve(full, False) is not None and d.solve(full) is None
    for i in full:
        row = d.solve(full-{i})
        assert row is not None and len(row) == len(parts)-1
        assert not any(q <= row for q in d.bans)
    print("minimal obstruction on", len(parts), "classes")


if __name__ == "__main__":
    verify_three(False)
    verify_three(True)
    for t in (2, 3, 5):
        rings(t)
