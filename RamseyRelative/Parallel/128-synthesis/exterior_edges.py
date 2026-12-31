"""Local checks for ExteriorEdges.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import edge, powers, conflicts, safe, rank


def eliminate(clauses, pins):
    arcs = [(s, t) for a,b in clauses for s,t in ((-a,b),(-b,a))]

    def bad(xs):
        seen = set().union(*(pins[x] for x in xs))
        while True:
            more = {v for u,v in arcs if u in seen} - seen
            if not more:
                return any(-u in seen for u in seen)
            seen |= more

    deleted = {x for x in pins if bad({x})}
    extra = {edge(x,y) for x,y in combinations(pins.keys()-deleted,2)
             if bad({x,y})}
    return deleted, extra


def test_logic():
    # Two return pairs, all cross clause systems with a model, up to four lists.
    lists = dict(enumerate(powers(range(1,5))))
    count = 0
    for cross in powers(list(product((1,2),(3,4)))):
        clauses = [(-1,-2),(-3,-4)] + list(cross)
        models = [t for t in powers(range(1,5))
                  if all(any((abs(a) in t)==(a>0) for a in c) for c in clauses)]
        if not models:
            continue
        drop, extra = eliminate(clauses, lists)
        for size in range(5):
            for selected in combinations(lists,size):
                forced = set().union(*(lists[x] for x in selected))
                possible = any(forced <= t for t in models)
                assert possible == (not drop.intersection(selected)
                                    and not any(e <= set(selected) for e in extra))
                count += 1
    print(count, "list comparisons with direct assignments")


def independent(q,g):
    return not any(e <= q for e in g)


def pack(paths):
    if not paths:
        return 0
    p = next(iter(paths))
    return max(pack(paths-{p}), 1+pack({e for e in paths if not e & p}))


def test_price():
    # Compare with literal triangle deletion even when one shore disappears.
    a,b = {0,1},{2,3}
    v = a|b|{4,5}
    extra = {edge(x,y) for x,y in product(a,b)}
    relevant = {edge(x,y) for x,y in combinations(v,2)
                if {x,y} & (a|b)} - extra
    count = 0
    for g in powers(relevant):
        triangles = {t for t in conflicts(v,g|extra) if len(t)==3 and t&a and t&b}
        actual = min(len(z) for z in powers(v) if all(z & t for t in triangles))
        price = min(len(a),len(b))
        for z in powers(v):
            if len(z)>=price or not independent(a-z,g) or not independent(b-z,g):
                continue
            paths = {frozenset((x,p,y)) for x,p,y in product(a-z,v-a-b-z,b-z)
                     if edge(x,p) in g and edge(p,y) in g}
            price = min(price,len(z)+pack(paths))
        assert price == actual
        count += 1
    print(count, "shore graphs checked against minimum triangle covers")


def test_cycles(copies, size):
    v = set(range(copies*size))
    g = {edge(i,i-i%size+(i+1)%size) for i in v}
    pairs = [edge(i,i+1) for i in range(0,len(v),size)]
    d = set().union(*pairs)
    o = v-d
    clauses = [(-x-1,-y-1) for x,y in pairs]
    pins = {z:{p+1 for p in d if edge(p,z) in g} for z in o}
    drop, extra = eliminate(clauses,pins)
    assert not drop and len(extra)==copies
    base = {e for e in g if e<=o}
    out = base|extra
    if size==5:
        assert len({c for c in conflicts(o,out) if len(c)==3})==copies
        return
    assert conflicts(o,out)==out
    assert rank(o,base)==rank(v,g)==3*copies
    assert rank(o,out)==2*copies
    for t in safe(o,out):
        assert any(independent(t|set(p),g) for p in product(*pairs))
    print(copies, "seven-cycles, cap drop", copies)


if __name__ == "__main__":
    test_logic()
    test_price()
    test_cycles(1,5)
    test_cycles(1,7)
    test_cycles(2,7)
