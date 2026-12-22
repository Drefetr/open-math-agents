"""All pure neighbourhoods on one population. See README.md for hypotheses."""
import json
from functools import lru_cache
from pathlib import Path
from Single import F12, TYPES

if not __debug__:
    raise RuntimeError("Enable assertions")

SCALE = 10000


def floor12(n):
    assert 41 <= n <= 66
    return F12[n-41]


@lru_cache(None)
def direct(a, E, p):
    # Extra sufficient test for the extension to all layers, by Turan alone.
    if all(E < 8*s-2*(s*s//3)+(18 if a-s == 25 else 16)
           for s in range(p,a-24)):
        return True
    return p > a-25 or (E <= 46 and
        (p >= 5 or (p >= 4 and (a <= 31 or (a == 32 and E == 44)))))


def check_drop():
    for a in range(29, 34):
        for E in range(44, 53, 2):
            for p in range(a-24):
                if not (E <= 46 and (p>=5 or (p>=4 and (a<=31 or a==32 and E==44)))):
                    continue
                q = 4 if direct(a, E, 4) else 5
                for t in range(a-24-q):
                    assert t <= 3
                    # A triangle among the three extras misses at least q spokes.
                    edges = q*t + max(0, t-1)
                    assert t != 3 or 2*q+3 <= edges
                    n = a-q-t
                    assert E < 8*(q+t)-2*edges + (18 if n == 25 else 16)
    for d in range(6, 14):
        assert 2*floor12(66-d) > 2*floor12(65-d)+9 > 2*floor12(64-d)+19


def cost(a, E, d, p):
    if direct(a, E, p):
        return 2*floor12(66-d)
    if E <= 42 or (E <= 50 and p) or p >= 2:
        return 2*floor12(65-d)+9
    return 2*floor12(64-d)+19


@lru_cache(None)
def columns(a, E, m, r):
    """Four blocks A, pure, mixed, inactive. Last entry is objective."""
    h = 67-a-m-r
    rows = [[], [], [], []]
    for q in range(8, 14):
        for g in range(min(m+r, 13-q)+1):
            for b in range(14-q-g):
                for t in range(b+1):
                    for n in range(min(m+r-g, b-t)+1):
                        gain = 2*(b-9)*(b-t-n)
                        rows[0].append((q,g,13-q-g-b,0,t,0,n,0,gain,2*t*(q+g+2*b)))
    for d, p in TYPES:
        for l in range(min(m+r, d-p)+1):
            cap = {10:51, 11:37, 12:26, 13:13}.get(d, 100)
            gain = 2*(d-9)*p - 2*max(0,8*p-cap)
            val = 2*cost(a,E,d,p)+4*d*(d-p-l)+2*h*max(9-d,0)
            rows[1].append((0,0,0,0,-p,-l,0,max(0,d-9),gain,val))
    for i, count in enumerate((m,r)):
        if not count:
            continue
        for q in range(4, 14):
            for g in range(min(1, m+r-1, 13-q)+1):
                if q+g < 5:
                    continue
                for b in range(0 if i else 6, min(13-q-g,5 if i else 8)+1):
                    for n in range(b+1):
                        for t in range(max(0,b-n-(m+r-1-g)), b-n+1):
                            w = q+g+2*b
                            val = 2*t*w-h*(w-18)
                            rows[2+i].append((0,0,0,q,0,t,-n,0,2*(b-9)*n,val))
    return rows


def system(H,a,E,D,e,X,c,m):
    r, h, u = 67-H-a, H-m, D-e-c
    assert 26 <= a <= 33 and 16 <= E <= 52 and E <= e and e % 2 == 0
    assert 0 <= u and 0 <= c <= 11 and 0 <= m+r <= 2 and min(m,r) >= 0
    return (a,h,m,r), (8*a+e,c,u,c,0,0,0,X,12*e-6*a), h*(1206-D-u+2*X)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


@lru_cache(None)
def minima(a,E,m,r,price):
    assert len(price) == 9 and all(type(x) is int for x in price) and price[-1] >= 0
    return tuple(min((SCALE*v[-1]-dot(price,v) for v in block), default=0)
                 for block in columns(a,E,m,r))


def margin(case, price):
    H,a,E,D,e,X,c,m = case
    sizes, rhs, budget = system(*case)
    mins = minima(a,E,m,sizes[-1],price)
    return dot(mins,sizes) + dot(price,rhs) - SCALE*budget


def discover(case):
    # Optional floating search. A price can be used only through margin().
    from scipy.optimize import linprog
    import numpy as np
    H,a,E,D,e,X,c,m = case
    sizes, rhs, _ = system(*case)
    mat = np.array([tuple(int(i==j) for i in range(4))+v
                    for j,block in enumerate(columns(a,E,m,sizes[-1])) for v in block])
    sol = linprog(mat[:,-1], A_eq=mat[:,:-2].T, b_eq=sizes+rhs[:-1],
                  A_ub=[-mat[:,-2]], b_ub=[-rhs[-1]])
    assert sol.success, case
    return tuple(round(x*SCALE) for x in (*sol.eqlin.marginals[4:], -sol.ineqlin.marginals[0]))


def prices():
    return tuple(map(tuple,json.loads(Path(__file__).with_suffix('.json').read_text())))
