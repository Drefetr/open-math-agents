"""Finite checks for TriangleCores.md. Excludes the external asymptotic estimates."""
from fractions import Fraction
from itertools import combinations
from cut_rewiring import edge, powers, safe, rank, conflicts
from three_vetoes import board, neighbours
from boundary_forests import matching


def erasure(t, private):
    a,x,z = 0,1,2
    g = board()
    b = 7 if private else z
    d = {x}|set(range(9,9+t-1))
    if private:
        g |= {edge(a,b),edge(b,x),edge(b,8)}
    for y in d-{x}:
        g |= {edge(a,y),edge(b,y)}
        if not private:
            g.add(edge(y,y+t))
    v = set().union(*g)
    c = rank(v,g)
    w = {a,x,z,5,6}|(({8}|(d-{x})) if private else {y+t for y in d-{x}})
    assert len(w)==c+1 and w in safe(v,g-{edge(a,x)})
    assert w-{a} in safe(v,g) and w-{x} in safe(v,g)
    assert not (neighbours(g,z)&(w&d)-{x})
    base = w-{a,x}
    maps = []
    for y in d-w:
        blocks = [q-{y} for q in conflicts(v,g) if y in q and q-{y}<=base]
        assert blocks
        assert all(q-neighbours(g,a) for q in blocks)
        maps.append(set().union(*blocks)-neighbours(g,a))
    assert matching(maps)==len(d-w)
    return len(d-w),len(neighbours(g,z)&d)


def sample(g,paid):
    v = set().union(*g)
    ts = [q for q in conflicts(v,g) if len(q)==3]
    remaining = [q for q in ts if not any(e<=q for e in paid)]
    bare = {e for e in conflicts(v,g) if len(e)==2}
    assert bare<=paid
    c = rank(v,g)
    total = [0]*(len(v)+1)
    counts = [0]*(len(v)+1)
    for u in powers(v):
        f = {e for e in paid if e<=u}
        f.update(edge(*sorted(t)[:2]) for t in remaining if t<=u)
        assert max(len(s) for s in powers(u) if not any(e<=s for e in f))<=c
        total[len(u)] += len(f)
        counts[len(u)] += 1
    for m in range(1,len(v)+1):
        p = Fraction(m,len(v))
        assert Fraction(total[m],counts[m])<=len(paid)*p**2+len(remaining)*p**3


def peel(g,l):
    active = set(g)
    count = 0
    while True:
        for e in active:
            i,j = e
            t = len(neighbours(active,i)&neighbours(active,j))
            if t<l:
                count += t
                active.remove(e)
                break
        else:
            break
    assert count<=len(g)*(l-1)
    assert count==sum(len(q)==3 for q in conflicts(set().union(*g),g))-sum(
        len(q)==3 for q in conflicts(set().union(*g),active))
    return active


if __name__=='__main__':
    g = board()
    bare = {e for e in conflicts(set(range(7)),g) if len(e)==2}
    for paid in (bare,bare|{edge(0,2)}):
        sample(g,paid)
    h = {edge(i,j) for i,j in combinations(range(9),2) if i//3!=j//3}
    assert peel(h,3)==h and not peel(h,4)
    assert not peel(g,2)
    print('sampling and peeling passed')
    for t in (2,3,4):
        assert erasure(t,False)==(t-1,t)
        assert erasure(t,True)==(0,1)
    print('both erasure controls passed')
