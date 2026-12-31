"""Exact grouping checks and synthetic tests of the private-array extraction."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def grouping(f, r):
    # At least two times in (x/r,x] and none below it, summed over x=r^-i.
    p = F(0)
    for k in range(1, f+1):
        coeff = (-1)**k * (comb(f, k)*(r**(-k)-1)
                             + f*(1-1/r)*comb(f-1, k-1))
        if k == 1:
            assert coeff == 0
        p += coeff/(1-r**(-k))
    assert 0 <= p <= 1-1/r
    if f == 2:
        assert p == (r-1)/(r+1)


def extract(sets, charges, size):
    # Each key is (record,row), each value is (column,tip).
    rows = {y for s,y in charges}
    e, m, q = len(charges), len(sets), len(rows)
    live = set(charges)
    while True:
        bad_s = {s for s in sets if 4*m*sum(i == s for i,y in live) < e}
        bad_y = {y for y in rows if 4*q*sum(j == y for i,j in live) < e}
        new = {(i,y) for i,y in live if i not in bad_s and y not in bad_y}
        if new == live:
            break
        live = new
    assert 2*len(live) >= e
    cells = {(y,charges[i,y][0]): (i,charges[i,y][1]) for i,y in live}
    assert len(cells) == len(live)
    for s in {i for i,y in live}:
        a = {y for i,y in live if i == s}
        cols = {y:{w for (v,w),(i,t) in cells.items() if v == y and i != s}
                for y in a}
        assert all(not (c & sets[s]) for c in cols.values())
        if len(a) < size:
            continue
        options = [(set(rs),set.intersection(*(cols[y] for y in rs)))
                   for rs in combinations(a,size)]
        r,j = max(options,key=lambda opt:len(opt[1]))
        total = sum(comb(sum(w in c for c in cols.values()),size)
                    for w in set.union(*cols.values()))
        assert len(j)*len(options) >= total
        if s is None:
            assert len(j) >= 2
        if not j:
            continue
        chosen = {key:cells[key] for key in product(r,j)}
        tips = {t for i,t in chosen.values()}
        assert tips <= sets[s] and len(tips) == len(chosen)
        assert len({i for i,t in chosen.values()}) == len(chosen)
        for (y,w),(i,t) in chosen.items():
            assert sets[i] & (r|j) == {y,w}
            assert tips - sets[i] == {t}


def example(d, copies):
    # A shared record takes all rows with distinct dummy columns.
    # Every grid activation takes one cell per copy.
    charges = {}
    for h,i in product(range(copies),range(d)):
        y = ('row',h,i)
        charges[None,y] = (('dummy',h,i),('base',h,i))
        for j in range(d):
            charges[(i,j),y] = (('col',h,j),('tip',h,i,j))
    tips = {t for w,t in charges.values()}
    sets = {s:tips.copy() for s,y in charges}
    for (s,y),(w,t) in charges.items():
        assert not sets[s] & {y,w}
        sets[s].remove(t)
        sets[s].update((y,w))
    for (s,y),(w,t) in charges.items():
        for i,points in sets.items():
            assert ({y,w} <= points) == (t not in points) == (s == i)
    extract(sets, charges, 3)


if __name__ == '__main__':
    for f,r in product(range(1,25),[F(101,100),F(5,4),F(2),F(9,2)]):
        grouping(f,r)
    for d,copies in [(3,2),(4,3),(6,2)]:
        example(d,copies)
    print('Exact geometric grouping and synthetic private arrays passed.')
