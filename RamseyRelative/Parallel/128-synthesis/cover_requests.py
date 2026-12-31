"""Local tests of CoverRequests.md. No Ramsey tables needed."""
from itertools import combinations
from random import Random
from boundary_forests import matching
from cut_rewiring import conflicts, edge, powers, safe

rng = Random(151)


def independent(s, edges):
    return not any(e <= s for e in edges)


def triangle_free(v, edges):
    return all(any(edge(*e) not in edges for e in combinations(t,2))
               for t in combinations(v,3))


def test(i, h, f, q, requests):
    sites = set(requests)
    v = i | sites | set().union(*h)
    rows = {s:{x for x in v if any(edge(x,y) in h for y in b)}
            for s,b in requests.items()}
    out = h | f | q | {edge(s,x) for s in sites for x in rows[s]}
    bad0 = conflicts(v-sites,h)
    bad = conflicts(v,out)
    assert f | q <= bad
    assert all(not all(edge(*e) in out for e in combinations(t,2))
               for t in combinations(v,4))
    for u in powers(sites):
        if not independent(u,q):
            continue
        b = set().union(*(requests[s] for s in u))
        assert independent(b,h)
    covers = [i-z for z in powers(i) if independent(z,f)]
    options = [s for s in powers(sites) if independent(s,q)]
    by_cover = all(matching([requests[s]&z for s in sel])==len(sel)
                   for sel in options for z in covers)
    by_bound = all(max(sum(requests[s]<=u for s in sel) for sel in options)
                   <= min(len(z&u) for z in covers) for u in powers(i))
    direct = True
    for sel in powers(v):
        if not independent(sel,bad):
            continue
        old, new = sel-sites, sel&sites
        possible = set().union(*(requests[s] for s in new))
        assert independent(old | possible,bad0)
        if matching([requests[s]-old for s in new]) != len(new):
            direct = False
    assert by_cover == by_bound == direct
    return direct


def random_tests():
    i = set(range(4))
    result = [0,0]
    for _ in range(100):
        h = {edge(x,y) for x in i for y in range(4,7) if rng.randrange(3)==0}
        h |= {edge(4,5)}
        # Retain tests with an original tip on the old edge.
        if not any({edge(x,4),edge(x,5)} <= h for x in i):
            h.update([edge(0,4),edge(0,5)])
        h.update([edge(1,6),edge(2,6)])
        rows = {x:{y for y in range(4,7) if edge(x,y) in h} for x in i}
        f = set()
        for x,y in combinations(i,2):
            if not rows[x]&rows[y] and triangle_free(i,f|{edge(x,y)}):
                f.add(edge(x,y))
        bare = conflicts(i|{4,5,6},h) & h
        def row(b):
            return set().union(*(rows[x] for x in b))
        def legal(b):
            return not any(edge(x,y) in bare and any(edge(y,z) in h for z in row(b))
                           for x in b for y in rows[x])
        bs = [b for b in powers(i)[1:] if legal(b)]
        req = {s:rng.choice(bs) for s in range(7,10)}
        viable = [b for b in bs if any(e<=b for e in f)]
        if _ % 3 == 0 and viable:
            req = {7:rng.choice(viable)}
        q = set()
        for x,y in combinations(req,2):
            if not row(req[x])&row(req[y]) and len(q)<2:
                q.add(edge(x,y))
        result[test(i,h,f,q,req)] += 1
    assert all(result)
    return result


def controls():
    # The two failed matchings.
    path = {edge(x,x+1) for x in range(3)}
    assert not test(set(range(4)),set(),path,set(),{4:{0,1},5:{1,2}})
    assert not test(set(range(3)),set(),{edge(0,1),edge(0,2)},set(),{3:{0}})
    # Adjacent labels from a partition of the pentagon edges.
    cycle = {edge(x,(x+1)%5) for x in range(5)}
    def shift(n):
        return {frozenset(x+n for x in e) for e in cycle}
    pairs = {edge(i,i+5) for i in range(5)}
    full = cycle | shift(5) | shift(10) | pairs
    full.update(edge(i+10,j+k) for i in range(5) for j in range(5)
                if edge(i,j) in cycle for k in (0,5))
    assert pairs.isdisjoint(conflicts(set(range(15)),full))
    parts = {edge(0,1),edge(3,4)}
    split = parts | {frozenset(x+5 for x in e) for e in cycle-parts}
    assert test(set(range(10)),split,{edge(i,i+5) for i in range(5)},
                shift(10),{i+10:{i,i+5} for i in range(5)})
    # Overlap graph of the family with one representative per repeated base.
    labels = set(range(5))
    h, base = set(), set()
    n = 5
    for i,j in combinations(labels,2):
        if edge(i,j) in cycle:
            continue
        h.add(edge(n,n+1))
        for x in (i,j):
            h.update([edge(x,n),edge(x,n+1)])
        base.update([n,n+1])
        n += 2
    for i in labels:
        h.update(shift(n))
        for j in range(n,n+5):
            h.update([edge(i,j),edge(n+5,j)])
            base.add(j)
        n += 6
    rows = {i:{x for x in base if edge(i,x) in h} for i in labels}
    assert all((not rows[i]&rows[j]) == (edge(i,j) in cycle)
               for i,j in combinations(labels,2))
    sites = set(range(n,n+3))
    out = h|cycle|{edge(s,x) for s in sites for x in base}
    assert conflicts(set(range(n+3)),out)&out == cycle
    assert triangle_free(base,{e for e in h if e<=base})
    assert min(len(labels-s) for s in powers(labels) if independent(s,cycle))==3


if __name__ == "__main__":
    controls()
    print("failed/passed random decoders:", random_tests())
