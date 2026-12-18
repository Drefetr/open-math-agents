"""Comparison and deletion inequalities. Original edge labels are frozen."""
from functools import cache
from model import THETA

# Order67LowerFloors.py PUBLISHED_12, starting at order 40.
BASE = (84,91,97,104,112,120,128,136,146,157,167,177,189,
        200,212,223,234,247,260,275,289,303,319,334,350,365,381)
OVERLAP = BASE[:11]+(178,190,201,213,225,237,250,261)+BASE[19:]


def ceil(x, y):
    return -(-x//y)


@cache
def terminal(j, overlap):
    n = 67-j
    assert 0 <= j <= 12
    table = OVERLAP if overlap else BASE
    f = [2*(i*i+table[n-1-i-40])-n*i for i in range(14)]
    # Each comparison has sum f <= 0. Support g by a constant minus x/y times f.
    def support(g):
        slopes = [(0,1)]+[(g[u]-g[v], f[v]-f[u]) for v in range(14)
                          for u in range(v+1,14) if f[v]>f[u]]
        return max(ceil(n*min(y*g[t]+x*f[t] for t in range(14)),y)
                   for x,y in slopes if x>=0)
    return 4*ceil(support(list(range(14))),2), support([58*i-THETA[i] for i in range(14)])


@cache
def paths(a, E, D, m, dense, overlap):
    """Maximum-current-weight strategy. j includes the deletion to colourability."""
    ebase = 14 if dense else 8
    assert m in (22,24) and (m==24 or not dense)
    # Every nonterminal deletion loses >=8 excess by Critical.cut_eight.
    out = {}
    for j in range(1, min(a-m+1, 1+(E-ebase)//8)+1):
        W,Q = terminal(j,overlap)
        for i in range(j):
            e = E if not i else ebase+8*(j-1-i)
            size = a if not i else m+j-1-i
            u = max(8,18-(2*D+10*i-e)//size)
            W += 2*u
            Q += 58*u-7*(u-8)
        out[j] = (W,Q)
    return out
