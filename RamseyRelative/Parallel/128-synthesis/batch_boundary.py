"""Small direct checks of BatchBoundary.md, using the original constraints."""
from itertools import product
from cut_rewiring import edge, conflicts, powers


def check(v, g, j, k, expected=None):
    hsys = conflicts(v, g)
    def inside(a):
        return frozenset(f for f in hsys if f <= a)
    def independent(a):
        return all(not e <= a for e in g)
    subsets = powers(v)
    h = max(len(a) for a in subsets if not inside(a))
    assert h == k+len(j) and not inside(j)
    r = v-j
    assert len(r) == (0,2,5)[k]+len(j)
    records = frozenset(f for f in hsys if f & j)
    assert len(records) == len(j)
    assert len(set().union(*records)) == sum(map(len, records))
    direct = {inside(a) for a in subsets if inside(a) <= records
              and len(a) == h+len(inside(a))}
    normal = set()
    for xs in product(*(f & r for f in records)):
        mapping = dict(zip(records, xs))
        d = r-set(xs)
        tops = [t for t in powers(d) if len(t)==k and not inside(t)]
        assert tops
        for l in powers(d):
            if independent(l):
                assert any(not t & l for t in tops)
        for i in powers(records):
            x = {mapping[f] for f in i}
            valid = any(not inside(t|x) for t in tops)
            if valid:
                normal.add(i)
            n = {z for z in d if any(edge(u,z) in g for u in x)}
            if independent(x) and independent(n):
                assert valid
    assert direct == normal
    assert all(frozenset([f]) in direct for f in records)
    if expected is not None:
        assert (records in direct) == expected
    return len(direct)


def encode(d, edges, k):
    # Each index v has a candidate m+v and a leaf 2m+v.
    m = len(d)
    j = frozenset(range(2*m,3*m))
    g = edges | {edge(m+x, y) for x in d for y in d if edge(x,y) in edges}
    g |= {edge(m+x, 2*m+x) for x in d}
    v = frozenset(range(3*m))
    assert conflicts(v,g) == g
    tops = [t for t in powers(d) if len(t)==k and not any(e <= t for e in edges)]
    predicted = {p for t in tops for p in powers(t)}
    actual = set()
    for w in powers(v):
        found = {x for x in d if {m+x,2*m+x} <= w}
        if len(w) == m+k+len(found) and all(e & j or not e <= w for e in g):
            actual.add(frozenset(found))
    assert actual == predicted and max(map(len, actual)) == k
    assert set().union(*actual) == d
    print(m, "individual blocks, largest batch", k)


def main():
    for m,k in ((2,1),(5,2)):
        encode(frozenset(range(m)), {edge(i,(i+1)%m) for i in range(m)}, k)
    for j in (1,2,4):
        for k in (0,1,2):
            size = (0,2,5)[k]
            v = frozenset(range(size+2*j))
            leaves = frozenset(range(size,size+2*j,2))
            g = {edge(x,x+1) for x in leaves}
            if size:
                g |= {edge(x,(x+1)%size) for x in range(size)}
            assert check(v,g,leaves,k,True)==2**j
    for extra in (0,1,2):
        v = frozenset(range(6+2*extra))
        leaves = frozenset([0,5]) | frozenset(range(6,len(v),2))
        g = {edge(i,i+1) for i in range(5)} | {edge(x,x+1) for x in leaves-{0,5}}
        assert check(v,g,leaves,1,False)==3*2**extra
    print("9 extremal completions and 3 path obstructions verified")


if __name__ == "__main__":
    main()
