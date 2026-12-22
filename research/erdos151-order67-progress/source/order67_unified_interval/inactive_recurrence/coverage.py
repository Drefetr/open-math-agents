"""Replay the contact prices with integer arithmetic only."""
import csv
from itertools import combinations_with_replacement
from pathlib import Path

BASE = Path(__file__).resolve().parent
Z = (17, 13, 8, 5, 2, 0)
MAX_PRIVATE = ((21, 27), (18, 26, 30), (24, 30, 33, 35), (22, 26), (), ())


def floor(a, d, U, V):
    values = []
    for i in range(Z[d-8]+1):
        q = (67-a) - Z[d-8] + i
        row = MAX_PRIVATE[d-8]
        cap = row[i] if i < len(row) else d * min(5, 14-d)
        values.append(U * max(q, 2*q-cap) + V*q)
    return min(values)


def verify(row):
    a,U,V,*p,R,c,t,s,g = row
    assert 22 <= a <= 34 and min(U,V,R,t,s,g) >= 0 and R <= a*V and t*s > 0
    x = {d: floor(a,d,U,V) for d in range(8,14)}
    for d in range(8,14):
        price = p[d-8] if d<13 else 0
        for missing in range(14-d):
            assert (13-d-missing)*((U+V)*d-price) + t*(d-8) + s*missing <= c+x[d]
        if d < 13:
            # Sum over k >= 6 and use R <= aV.
            assert 6*(price+g)-R <= (6*d-a)*V
    for k in range(6):
        for ds in combinations_with_replacement(range(8,13),k):
            D = sum(ds)
            for m in range(k+1):
                A = 5*(sum(p[d-8] for d in ds) + g*m - R)
                B = sum(ds[:m])
                cap = a - (k-m)
                rho = max(0, D-cap)
                if k==2 and m<2 and not rho:
                    i,j = ds
                    # Factor 60 clears the two possible denominators 13-i,13-j.
                    payment = sum(max(0,x[u+1]-x[u]-(U+V)*(13-v))*(60//(13-u))
                                  for u,v in ((i,j),(j,i)))
                    assert 60*A <= 5*payment + 120*V*B
                    rho = 1
                assert A <= 5*V*rho + 2*V*max(0,B-2*rho) + 5*U*max(0,D-2*cap), (a,ds,m)
    return a,(t,s,g,c*a+R*(67-a))


def prices():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    out = {a: [] for a in range(22,35)}
    with (BASE/'coverage.csv').open() as f:
        reader=csv.reader(f)
        next(reader)
        for record in reader:
            a,cut = verify(list(map(int,record)))
            out[a].append(cut)
    return out


if __name__=='__main__':
    for a,rows in prices().items():
        print(a,2*min(y//(2*t) for t,s,g,y in rows),rows)
