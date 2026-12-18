"""Exact price replay for the H=34, a=33, E=D=52 obstruction."""
import csv
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 10**8
ROOTS = range(10,14)
ZERO = (17,8,3,0)


@lru_cache(None)
def deficit(i,p,M,B):
    """Maximise the active cap-two deficit after charging active private groups."""
    Y = i-p
    zmax = ZERO[i-10]
    F = (50+(Y>6),36+(Y>6),25,13)[i-10]
    f = min(F, 33-p+zmax, 2*(33-p))
    best = 0
    for z in range(min(M,zmax)+1):
        for s in range(min((14-i)*Y,33-p-z)+1):
            if i == 11:
                edges = max(0,z-3)*max(0,s-Y)
                inside = 2*((z*max(0,z-4)+1)//2)
                if edges+inside > 12*z or edges > B+2*(M-z):
                    continue
            if i == 12 and z*max(0,s-Y) > B+M-z:
                continue
            best = max(best,2*z+s)
    return f, min(f,best)


def profiles():
    for b in range(14):
        k = 13-b if b <= 5 else 0
        for p in range(min(b,{10:7,11:6,12:5,13:4}.get(b,b))+1):
            for M in (range(8*p,12*p+1) if b>=10 else (0,)):
                for t in ((0,*ROOTS) if b>p else (0,)):
                    yield b,k,p,M,t


def column(profile,B):
    b,k,p,M,t = profile
    A = int(k>0)
    e = k-8*A
    c = {i:(b-p if t==i else 0) for i in ROOTS}
    row = [1,A,e,p-A*b,A*p]
    row += [c[i]-b*(b==i) for i in ROOTS]
    row += [A*c[i]-p*(b==i) for i in ROOTS]
    row += [k*c[i]-M*(b==i) for i in ROOTS]
    row += [(b==i)*c[j]-(b==j)*c[i] for i,j in combinations(ROOTS,2)]
    assert len(row)==23
    row += [6*A-11*e-e*(e-1)+2*(b-9)*p]
    for i in ROOTS:
        f,g = deficit(i,p,M,B) if b==i else (0,0)
        row += [c[i]*p-(b==i)*(2*(33-p)-f),
                c[i]*p*(1+A)-(b==i)*(2*(33-p)-g),
                c[i]*A*p-(b==i)*max(0,M-g)]
    return row


def rhs(B):
    return [67,33,52,0,2*B]+[0]*31


def dot(y,r):
    assert len(y)==len(r)==36
    return sum(a*b for a,b in zip(y,r))


def check():
    prices = json.loads((HERE/'ConflictPrices.json').read_text())
    assert len(prices) == 11
    labels = list(profiles())
    for B in range(57):
        y = prices[min(B,10)]
        assert all(type(v) is int for v in y)
        assert max(y[23:])<=0
        # Coefficients of the four nonnegative half-loss variables.
        assert all(-2*y[23]+y[26+3*j]>=0 for j in range(4))
        for z in labels:
            assert dot(y,column(z,B)) >= SCALE*max(0,z[0]-9)
        bound = dot(y,rhs(B))//SCALE
        assert bound < 76
        print('Internal bare edges',B,'X upper',bound)
    print(57*len(labels),'integer column tests passed.')


def frontier():
    with (HERE.parent/'integration'/'frontier.csv').open(newline='') as file:
        rows=[list(map(int,(g['a'],g['E'],g['D_low'],g['D_high'],g['X_low'])))
              for g in csv.DictReader(file) if g['H']=='34']
    assert [row for row in rows if row[1]>50] == [[33,52,52,52,76]]
    print('Combined with the integration table, H=34 implies E <= 50.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
    frontier()
