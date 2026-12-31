"""Finite checks for ExteriorLosses.md. No search over graph orders."""
from itertools import combinations, product
from cut_rewiring import edge, powers, conflicts, rank


def ok(x, h):
    return not any(e <= x for e in h)


def verify(v, g, w, c, h=None):
    if h is None:
        h = conflicts(v, g)
    blocks = [e for e in h if e <= w]
    assert sum(map(len, blocks)) == len(set().union(*blocks))
    assert c == len(w)-len(blocks)
    core = w-set().union(*blocks)
    choices = powers(w)
    prices = {x:len(x)-sum(bool(e & x) for e in blocks) for x in choices}
    allowed = [x for x in choices if ok(x, blocks)]
    exterior = powers(v-w)
    total = 0
    for a in exterior:
        mixed = [e for e in h if e <= w|a and e & a and e & w]
        records = {e & w for e in mixed}
        loss = min(cost for x,cost in prices.items() if all(x & e for e in records))
        best = max(len(x) for x in allowed if ok(x|a, mixed))
        assert best+loss == c
        assert max(len(y) for y in powers(a) if ok(y,h)) <= loss
        if len(a) == 1:
            z, = a
            ns = {x for x in w if edge(z,x) in g}
            doubles = [e & ns for e in blocks if len(e & ns) == 2]
            bare = {x for x in core if edge(z,x) in h}
            assert 2*len(ns & core)+2*len(bare)+len(doubles) >= 4
            positions = set().union(*doubles)
            forbidden = {x for x in positions if any(a|{x,k} in h for k in core)}
            link = set(doubles) | {e for e in records if e <= positions and len(e)==2}
            possible = ok(core|a,h) and any(not forbidden & set(p) and ok(set(p),link)
                                            for p in product(*doubles))
            assert possible == (loss == 0)
        total += 1
    print(len(blocks), "blocks,", total, "exterior sets verified")


def sharp():
    w = frozenset(range(12))
    f = {edge(x,(x+j)%8) for x in range(8) for j in (1,4)}
    base = f | {edge(8+i,x) for i in range(4) for x in (i,i+4)}
    assert rank(frozenset(range(8)), f) == 3
    for t in (1,2):
        a = frozenset(range(12,12+t))
        g = base | {edge(z,x) for z in a for x in range(8)}
        assert rank(w|a,g) == max(8,t+7)
        if t == 1:
            verify(w|a,g,w,8)
        print(t, "common exterior vertices, rank", max(8,t+7))


def other():
    # Separate bare blockers at 5 and 8. The two exterior vertices
    # together also force position 0 by a retained triangle.
    w = frozenset(range(6)) | {8}
    v = w | {6,7}
    g = {edge(0,1),edge(1,2),edge(2,0),edge(3,4),edge(5,6),edge(8,7),
         edge(6,7),edge(0,6),edge(0,7),edge(6,3),edge(7,4)}
    assert rank(v,g) == 5
    verify(v,g,w,5)


if __name__ == "__main__":
    sharp()
    other()
