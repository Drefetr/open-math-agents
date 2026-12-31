"""Small exact tests for SimultaneousArrivals.md, using frozen original edges."""
from functools import lru_cache
from itertools import combinations, product
from cut_rewiring import edge, conflicts, rank, powers
from forced_shores import V, edges
from region_exchanges import pairings


def suppress(v, g, w, requested, singleton=None):
    """Return the graph for the exact unanchored test in section 1."""
    assert requested <= v-w
    assert singleton in w if len(v) % 2 else singleton is None
    remaining = v - {singleton}
    return remaining, {e for e in g if e <= remaining and not e <= w
                       and (e & w or not e & requested)}


def maximum_matching(v, g):
    @lru_cache(None)
    def match(t):
        if not t:
            return frozenset()
        x = min(t)
        best = match(t-{x})
        for y in t-{x}:
            e = edge(x, y)
            if e in g:
                trial = match(t-e) | {e}
                if len(trial) > len(best):
                    best = trial
        return best
    return match(frozenset(v))


def components(v, g):
    while v:
        q = {min(v)}
        while True:
            r = q | set().union(*(e for e in g if e <= v and e & q))
            if q == r:
                break
            q = r
        yield q
        v = v-q


def check_base():
    ring = set(range(12,17))
    c5 = {edge(i, 12+(i-11) % 5) for i in ring}
    contacts = {edge(x,y) for x,y in zip([1,2,3,4,5,7], [13,15,13,15,16,13])}
    v = V | ring
    g = edges | c5 | contacts
    w = {0,1,2,3,4,5,7,12,14}
    assert rank(V, edges) == 6 and rank(ring,c5) == 2
    assert contacts <= conflicts(v,g)
    assert not any(q <= w for q in conflicts(v,g-{edge(0,1)}))
    assert not any(q <= w-{0} for q in conflicts(v,g))
    assert all(not all(edge(*p) in g for p in combinations(q,2))
               for q in combinations(v,4))
    u,h = suppress(v,g,w,set(),0)
    ms = list(pairings(u,h))
    assert set().union(*ms) == {e for e in h if e & w}
    print(len(ms), "base pairings cover all", len(set().union(*ms)), "outward edges")
    return v,g,w


def check_example():
    v,g,w = check_base()
    block = set(range(17,25))
    m8 = {edge(17+i,17+(i+j)%8) for i in range(8) for j in (1,4)}
    top = {17,19,22}
    y = {20,23}
    links = {edge(i,j) for i,j in product(y, (6,8))}
    assert rank(block,m8) == len(top)
    assert not any(e <= top or e <= y for e in m8)
    assert set().union(*pairings(block,m8)) == m8
    v, g, w = v | block, g | m8 | links, w | top
    assert len(list(components(v,g))) == 1
    assert links <= conflicts(v,g)
    assert not any(q <= w for q in conflicts(v,g-{edge(0,1)}))
    assert not any(q <= w-{0} for q in conflicts(v,g))
    for p in powers(y):
        assert len({x for x in top if any(edge(x,z) in g for z in p)}) >= len(p)
        u,h = suppress(v,g,w,p,0)
        assert (2*len(maximum_matching(u,h)) == len(u)) == (p != y)
    parts = list(components(u-top,h))
    assert sum(len(q)%2 for q in parts) == 5
    print("safe pair fails jointly, odd component sizes", sorted(map(len,parts)))


def check_barriers():
    # Check the saturation assertions of section 2 on the eight-vertex block.
    v = set(range(8))
    g = {edge(i,(i+j)%8) for i in v for j in (1,4)}
    top = {0,2,5}
    requests = [p for p in powers(v-top) if not any(e <= p for e in g)]
    failures = []
    for p in requests:
        _, h = suppress(v,g,top,p)
        if len(maximum_matching(v,h)) < 4:
            failures.append(p)
    # Every even-order prescription can also be tested by deleting its
    # two endpoints before suppressing the undelivered requests.
    anchors = 0
    for p in requests:
        _, h = suppress(v,g,top,p)
        for a,b in product(top,p):
            if edge(a,b) not in g:
                continue
            keep = v-{a,b}
            _, reduced = suppress(keep,{e for e in g if e <= keep},top-{a},p-{b})
            assert reduced == {e for e in h if e <= keep}
            assert any(edge(a,b) in m for m in pairings(v,h)) == (
                2*len(maximum_matching(keep,reduced)) == len(keep))
            anchors += 1
    assert anchors
    print(anchors, "even prescriptions including a requested point")
    count = 0
    for p in failures:
        if any(t < p for t in failures):
            continue
        _, h = suppress(v,g,top,p)
        cuts = [s for s in powers(v) if sum(len(t)%2 for t in components(v-s,h)) > len(s)]
        for s in cuts:
            if any(s < a for a in cuts):
                continue
            count += 1
            cc = list(components(v-s,h))
            assert not p & s and len(cc) == len(s)+2
            for q in cc:
                assert len(q)%2 and all(2*len(maximum_matching(q-{x},h)) == len(q)-1
                                        for x in q)
            for x in p:
                _, h1 = suppress(v,g,top,p-{x})
                for m in pairings(v,h1):
                    e, = m-h
                    assert x in e and not any(e <= q for q in cc)
    assert count
    print(count, "maximal barriers for minimal failures")


if __name__ == "__main__":
    check_example()
    check_barriers()
