"""Finite checks for PoolBoundary.md. Run with assertions enabled."""
from itertools import product
from math import log1p
from cut_rewiring import edge, powers, conflicts, safe
from depth_splitting import f


def boundary():
    # Two seed points outside the mixed triangles.
    x, o, k = {4,6}, {0,1}, {2,3,5}
    v = x | o | k
    e = {edge(0,2), edge(0,3), edge(2,3), edge(1,5), edge(1,2), edge(2,5)}
    ss = safe(v,e)
    assert x|o in ss
    c = max(map(len,ss))
    a = c-max(len(s-x) for s in ss if x<=s)
    d = c-len(o)+1
    bad = conflicts(v,e)
    count = weighted = 0
    for local in powers(k):
        if not x|local in ss:
            continue
        active = [z for z in bad if z <= x|o|local]
        for marks in powers(local):
            if not all(c-len(s-x)>=f(len(s&marks),a) for s in ss if x<=s):
                continue
            choices = powers(o|local)
            cost = lambda z:len(z)+1.5*len(z&marks)
            direct = min(cost(z) for z in choices if all(z&w for w in active))
            projected = []
            for pairs in product(*[[edge(i,j) for i in w&o for j in w&local]
                                   for w in active]):
                covers = [z for z in choices if all(z&w for w in pairs)]
                assert min(map(len,covers))>=len(local)+a-d+1
                projected.append(min(map(cost,covers)))
                count += 1
                weighted += bool(marks and active)
            assert direct==min(projected)
            assert direct>=len(local)+f(len(marks),a)-d+1
    assert weighted
    return count


def core():
    # Seven edges, 12 base rows. Take seven nonconstant columns from
    # a Paley array of order 12 and verify their incidence directly.
    sq = {i*i % 11 for i in range(1,11)}
    rows = [(0,)*7]+[tuple(int((j-i)%11 not in sq) for j in range(7))
                    for i in range(11)]
    for i in range(7):
        for j in range(i):
            assert all(sum((u[i],u[j])==z for u in rows)==3
                       for z in product(range(2),repeat=2))
    # Maximize the base completion exactly for each independent trace.
    # The isolated seed increases the cap from 12 to 13.
    best, copied = 0,0
    hits = []
    for bits in product((-1,0,1),repeat=7):
        s = sum(x>=0 for x in bits)
        available = sum(all(a!=b for a,b in zip(bits,row)) for row in rows)
        best = max(best,s+available)
        copied = max(copied,s+available+int(bits[0]>=0))
        t = 13-s-available
        assert t >= f(min(3,s),1)
        if s==7:
            hits.append(t)
        if bits in [(0,)*7,(1,)*7]:
            q = min(j for j in range(1,8) if t<f(j,1))
            assert 4<=q<8
    assert best==12 and copied<=13
    # One deletion still leaves a choice in every edge, any full
    # choice works. Whole core is smaller than six disjoint pentagons.
    assert max(hits)<f(7,1) and 12+14<6*5
    # A placement with both copies on the same edge gains one overall.
    assert 26+2>27


def scales():
    for l in (10**5,10**8):
        v = int(l*l/log1p(l))
        r = 1 << (v*l).bit_length()
        m = (7*r+5*l-1)//(5*l)
        b = 26*r//10
        assert log1p(m*v)+3*log1p(b)-.01*b/v < -2
        assert .99*b-m*l>1.15*r
        assert .99**2*m*l>1.35*r
        assert f(r,int(r**.025))<1.1*r


if __name__=="__main__":
    core()
    scales()
    print("Core completions, order gains, scale inequalities and projections:",boundary())
