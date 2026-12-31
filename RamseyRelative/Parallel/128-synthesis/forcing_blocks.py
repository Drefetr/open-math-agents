"""Local tests for ForcingBlocks.md. Run with assertions enabled."""
from fractions import Fraction
from cut_rewiring import conflicts, edge, powers


def check(v, g, u, a):
    hsys = conflicts(v, g)
    def inside(w):
        return frozenset(f for f in hsys if f <= w)
    def disjoint(fs):
        return len(set().union(*fs)) == sum(map(len, fs))
    blocks = inside(u)
    assert disjoint(blocks) and not u & a
    assert inside(u|a) == blocks | inside(a)
    c = max(len(x) for x in powers(v) if not inside(x))
    h = c-len(u)+len(blocks)
    safe = [x for x in powers(a) if not inside(x)]
    assert max(map(len, safe)) == h
    tops = [x for x in safe if len(x) == h]
    deg = lambda x,w: sum(edge(x,y) in g for y in w)
    batches = forced = samplings = 0
    for k in tops:
        z = {x for x in a-k if len(inside(k|{x})) == 1}
        assert len(z) >= 2*len(a-k)-sum(deg(x,k) for x in a-k)
        for y in powers(z):
            if any(len(f & y) >= 2 for f in inside(k|y)):
                continue
            fs = inside(u|k|y)
            assert disjoint(fs) and len(fs) == len(blocks)+len(y)
            batches += bool(y)
        for i in range(1,h+1):
            tier = {x for x in a-k if deg(x,k) == i and
                    sum(edge(x,y) in hsys for y in k) == i}
            if not tier:
                continue
            for t in (Fraction(1,3),Fraction(1,2),Fraction(1)):
                lhs = sum(t**i/(1+t**i*deg(x,tier)) for x in tier)
                assert lhs <= h*t
                samplings += 1
    for j in powers(a):
        if not j:
            continue
        for r in powers(a-j):
            records = inside(j|r)-inside(r)
            extensions = [k for k in tops if k <= r]
            if not extensions or len(records)>len(j):
                continue
            assert len(records)==len(j) and disjoint(records)
            assert all(len(f & j)==1 for f in records)
            assert all(inside(k|j)==records for k in extensions)
            assert all(set().union(*records)-j <= k for k in extensions)
            forced += 1
    print(len(tops), "cores,", batches, "candidate batches,", forced,
          "forced batches,", samplings, "sampling checks")
    return batches, forced, samplings


def triangle(x):
    return {edge(x,x+1),edge(x+1,x+2),edge(x,x+2)}


if __name__ == "__main__":
    # A prescribed triangle, then three disjoint bare pairs.
    u = frozenset(range(3))
    a = frozenset(range(3,9))
    g = triangle(0) | {edge(x,x+1) for x in (3,5,7)}
    assert all(check(u|a, g, u, a))
    # Here h=3, M(2)=5, l=6. The cheap core forces j=2.
    assert 2*(6-3)-3 > 1*(1+min(1,2))
    # A new triangle can be forced even with no degree-one contact.
    a = frozenset(range(3,6))
    assert check(u|a, triangle(0)|triangle(3), u, a)[:2] == (3,3)
    # Eight-cycle with opposite chords, including active degree-two points.
    a = frozenset(range(8))
    g = {edge(i,(i+j)%8) for i in a for j in (1,4)}
    assert check(a,g,frozenset(),a)[2]
