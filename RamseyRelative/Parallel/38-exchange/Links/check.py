"""Finite certificate checks for report 38. No search input."""
from itertools import combinations, product


def subsets(points):
    ordered = sorted(points)
    for size in range(len(ordered) + 1):
        yield from map(frozenset, combinations(ordered, size))


def pairs(points):
    return set(map(frozenset, combinations(points, 2)))


def edge(a, b):
    assert a != b
    return frozenset((a, b))


class Graph:
    def __init__(self, vertices, edges):
        self.v = set(vertices)
        self.e = set(edges)
        assert all(len(e) == 2 and e <= self.v for e in self.e)
        self.n = {v: set() for v in self.v}
        for a, b in self.e:
            self.n[a].add(b)
            self.n[b].add(a)
        self.tri = {frozenset((a, b, c)) for a, b in self.e
                    for c in self.n[a] & self.n[b]}
        self.bare = self.e - set().union(*(pairs(t) for t in self.tri))
        for a, b, c in self.tri:
            assert not self.n[a] & self.n[b] & self.n[c]

    def drop(self, deleted):
        return Graph(self.v - deleted, (e for e in self.e if e.isdisjoint(deleted)))

    def safe(self, s):
        return s <= self.v and not any(e <= s for e in self.bare | self.tri)

    def independent(self, s):
        return s <= self.v and not any(e <= s for e in self.e)


def pentagon():
    # Rim b=0,1,2,3,4 and outside vertices a,d,e,z=5,6,7,8.
    rim = {edge(i, (i+1) % 5) for i in range(5)}
    diagonals = pairs(range(5)) - rim
    extras = [s for s in subsets(range(1, 5)) if not pairs(s) & rim]
    count = 0
    for extra, d, e in product(extras, diagonals, diagonals):
        a = extra | {0}
        edges = rim | {edge(i, 8) for i in (5, 6, 7)}
        edges |= {edge(i, j) for i, contacts in enumerate((a, d, e), 5) for j in contacts}
        if extra == {1, 4}:
            colors = [1, 0, 1, 1, 0]
            colors[min({2, 3} - d)] = 2
        else:
            options = [[(0, 1, 2, 1, 2)[(i - pos) % 5] for i in range(5)]
                       for pos in range(5)]
            colors = next(c for c in options if len({c[i] for i in d}) == 1
                          and len({c[i] for i in a}) <= 2)

        def free(contacts):
            return {0, 1, 2} - {colors[i] for i in contacts}

        ca = 2 if extra == {1, 4} else min(free(a))
        ce = min(free(e))
        cd = 2 if extra == {1, 4} else min((free(d) & {ca, ce}) or free(d))
        colors.extend((ca, cd, ce))
        colors.append(min(free((5, 6, 7))))
        assert set(colors) <= {0, 1, 2} and all(colors[i] != colors[j] for i, j in edges)
        count += 1
    assert count == 200
    print("pentagon: 200 proper colourings checked on the nine-point cases")


def weak():
    # 0,1,2 = u,v,w. 3,4 = T_u,T_w. 5 = p.
    triangles = {frozenset(t) for t in ((0, 1, 2), (0, 2, 5),
                                        (0, 3, 5), (2, 4, 5))}
    g = Graph(range(6), set().union(*(pairs(t) for t in triangles)))
    assert g.tri == triangles and not g.bare
    assert max(len(s) for s in subsets(g.v) if g.safe(s)) == 4
    t = {3, 4}
    assert {r for r in g.tri if r <= t | {0, 1, 2}} == {frozenset((0, 1, 2))}
    h = g.drop({0, 1})
    assert h.bare == {edge(3, 5)}
    inherited = {i for i in h.v - t if g.safe(t | {i})}
    intrinsic = {i for i in h.v - t if h.safe(t | {i})}
    assert inherited == {2, 5} and intrinsic == {2}
    assert [g.safe(t | {2} | s) for s in ({0}, {1}, {0, 1})] == [True, True, False]
    print("weak: cap 4, inherited extensions [2, 5], intrinsic [2], returns 11")


def tight():
    # All labels here are single characters, including the numbered vertices.
    a, b = set("xyzpr"), set("1234q")
    path = "1x2y3z4"
    bare = {edge(i, j) for i, j in zip(path, path[1:])} | {edge("q", v) for v in a}
    g = Graph(a | b, bare | {edge(p, i) for p in "pr" for i in "1234"}
              | set(map(frozenset, ("13", "14", "24"))))
    assert g.bare == bare and set.union(*(g.n[v] for v in a)) == b
    assert {v for i in "1234" for v in a if edge(i, v) in g.bare} == set("xyz")
    assert max(len(s) for s in subsets(g.v) if g.safe(s)) == 5
    reverse = dict(zip("1234xyz", "4321zyx"))
    count = 0
    for row in subsets(g.v):
        if not g.independent(row):
            continue
        if row <= a:
            witness = b
        elif row <= b:
            witness = a
        else:
            flip = "1" in row or "2" in row

            def orient(s):
                return {reverse.get(v, v) for v in s} if flip else set(s)

            normalized = orient(row)
            assert normalized <= set("x34") or normalized <= set("xy4")
            witness = orient("pryz1" if normalized <= set("x34") else "pr12z")
        assert len(witness) == 5 and g.safe(witness) and row.isdisjoint(witness)
        count += 1
    print(f"tight: 1024 subsets, cap 5, {count} independent rows with certified misses")


def groups():
    # Seed edges xy,yz,zx,zs. Roots x,y,z,s,h numbered 0,...,4.
    seed, helper = set(range(4)), 4
    seed_edges = pairs({0, 1, 2}) | {edge(2, 3)}
    blocks = []
    tracks, rungs, bare, spokes = set(), set(), set(), set()
    for root in range(5):
        start = 5 + 20 * root
        for i in range(5):
            j = start + 4 * i
            l, lp, r, rp = block = tuple(range(j, j + 4))
            blocks.append(block)
            bare.update((edge(l, rp), edge(rp, lp), edge(lp, r)))
            rungs.add(edge(l, r))
            for k in (0, 2):
                tracks.add(edge(j + k, start + 4 * ((i + 1) % 5) + k))
                for center in {root, helper}:
                    spokes.add(edge(center, j + k))
    g = Graph(range(105), seed_edges | tracks | rungs | bare | spokes)
    assert g.n[0] & g.n[1] == {2} and g.n[0] & g.n[3] == {2}
    for tri in g.tri:
        if not tri <= seed:
            assert len(pairs(tri) & spokes) == 2
            assert len(pairs(tri) & (rungs | tracks)) == 1
    checks = misses = 0
    for d in subsets(seed):
        h = g.drop(d)
        assert h.bare & (bare | rungs | tracks) == bare
        assert all(e & (seed | {helper}) for e in h.tri)
        for index, block in enumerate(blocks):
            root = index // 5
            left, right = frozenset(block[:2]), frozenset(block[2:])
            for s in subsets(block):
                checks += 1
                if h.safe(s):
                    assert len(s) <= 2
                    if root in h.v and h.safe(s | {root}) and len(s) == 2:
                        assert s in (left, right)
                if h.independent(s):
                    choice = right if s & left else left
                    assert choice.isdisjoint(s) and h.safe(choice)
                    misses += 1
        for root in (seed | {helper}) - d:
            # All 32 full-shore words must exhibit a track triangle.
            for bits in product((0, 1), repeat=5):
                contacts = [blocks[5 * root + i][2 * bits[i]] for i in range(5)]
                assert any(frozenset((root, contacts[i - 1], contacts[i])) in h.tri
                           for i in range(5))
    # Positive pair in the same host. All undamaged groups retain their
    # upper-bound conflicts, with the only lost seed root absent.
    l, lp, r, rp = blocks[0]
    before = g.drop({0})
    h = g.drop({0, l})
    assert all(e in h.bare for e in before.bare if l not in e)
    assert all(t in h.tri for t in before.tri if l not in t)
    assert {s for s in subsets({lp, r, rp}) if len(s) >= 2 and h.safe(s)} == {edge(r, rp)}
    out = Graph(g.v, h.e | {edge(0, r), edge(l, rp), edge(0, l)})
    assert out.tri == h.tri and len(out.e - out.bare) < len(g.e - g.bare)
    print(f"groups: 105 vertices, 16 seed deletions including empty, {checks} local subsets")
    print(f"groups: {misses} certified local misses, 32 words per surviving root, pair verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    pentagon()
    weak()
    tight()
    groups()
