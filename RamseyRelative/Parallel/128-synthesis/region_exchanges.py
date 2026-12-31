"""Exact small checks for RegionExchanges.md. All matchings use frozen edges."""
from itertools import combinations, permutations
from cut_rewiring import edge, conflicts, powers
from adjacent_classes import Decoder
from forced_shores import V, edges
from combined_control import witnesses


def pairings(v, g):
    if not v:
        yield frozenset()
        return
    x = min(v)
    for y in v-{x}:
        e = edge(x, y)
        if e in g:
            for rest in pairings(v-e, g):
                yield rest | {e}


def cycle(m, other, e):
    assert e in other-m
    part = {e}
    while True:
        vertices = set().union(*part)
        new = {q for q in m ^ other if q & vertices}
        if new == part:
            return part
        part = new


def region(m, s):
    return set(s).union(*(e for e in m if e & s))


def rotations_and_prices():
    v = set(range(6))
    fixed = {edge(0,1),edge(2,3),edge(4,5)}
    free = {edge(x,y) for x,y in combinations(v,2)}-fixed
    rotations = prices = positive = 0
    for extra in powers(free):
        g = fixed | extra
        if any(all(edge(x,y) in g for x,y in combinations(q,2))
               for q in combinations(v,4)):
            continue
        bare = {e for e in conflicts(v, g) if len(e) == 2}
        all_m = list(pairings(v, g))
        s = {0,2}
        if edge(0,2) in bare:
            continue
        valid = [m for m in all_m if edge(0,2) not in m]
        score = lambda m: len(m & bare)
        m = max(valid, key=score)
        mates = {x:y for e in m for x,y in permutations(e)}
        if edge(mates[0],2) in bare and edge(mates[2],0) in bare:
            assert edge(0,mates[0]) in bare and edge(2,mates[2]) in bare
            rotations += 1
        for x in s:
            for y in v-region(m,s):
                e = edge(x,y)
                targets = [t for t in valid if e in t]
                if not targets:
                    continue
                costs = []
                for t in targets:
                    switched = m ^ cycle(m,t,e)
                    assert switched in valid and y in region(switched,s)
                    assert region(m,s)-region(switched,s)
                    assert score(t) <= score(switched) <= score(m)
                    costs.append(score(m)-score(switched))
                assert min(costs) == score(m)-max(map(score,targets))
                prices += 1
                positive += min(costs) > 0
    print("rotations, forced pairs, positive costs:", rotations, prices, positive)
    assert rotations and prices and positive


def witness_support():
    tests, failure = witnesses(V, edges, 6)
    assert not failure
    for t, a, b in tests:
        found = False
        # Reconstruct each possible omitted endpoint of this orientation.
        for v in V-t:
            e = edge(a,v)
            w = t | {v}
            if e not in edges or any(q <= w for q in conflicts(V, edges-{e})):
                continue
            found = True
            for f in edges-{e}:
                if f <= w:
                    assert any(all(edge(z,x) in edges for x in f) for z in V-w)
        assert found
    print("oriented module tests:", len(tests))


def ring_move(t):
    # I takes all triangle vertices and the odd positions on each path.
    g = {edge(*p) for p in combinations(range(3),2)}
    s = set(range(3))
    m = set()
    for i in range(3):
        root = 3+i
        path = list(range(6+2*t*i,6+2*t*(i+1)))
        ring = [root]+path
        g.update(edge(a,b) for a,b in zip(ring, ring[1:]+ring[:1]))
        m.add(edge(i,root))
        m.update(edge(a,b) for a,b in zip(path[::2], path[1::2]))
        s.update(path[::2])
    z, w = 6+6*t, 7+6*t
    v = set(range(w+1))
    m.add(edge(z,w))
    g.update(m)
    assert all(z not in region(p,s) for p in pairings(v,g))
    g.update({edge(0,z),edge(3,w)})
    new = m ^ {edge(0,3),edge(z,w),edge(0,z),edge(3,w)}
    assert all(e in conflicts(v,g) for e in m | new)
    def solve(p):
        d = Decoder(p,g)
        selected = {i for i,q in enumerate(d.classes) if set(q) & s}
        assert d.solve(selected, False) is not None
        return d.solve(selected)
    assert solve(m) is None and solve(new) is not None
    assert region(new,s)-region(m,s) == {z}
    assert region(m,s)-region(new,s) == {3}
    print("zero-loss change on", len(s), "classes")


if __name__ == "__main__":
    rotations_and_prices()
    witness_support()
    for t in (2,3,5):
        ring_move(t)
