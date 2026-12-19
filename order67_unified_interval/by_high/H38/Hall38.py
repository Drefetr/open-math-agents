"""Exact support-sensitive coverage inequalities. See Hall38.md."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Run with assertions")

# At d anchors: maximum order of W, then caps in descending order of |W|.
CAP = {8:(17,[21]), 9:(13,[18,26,30]), 10:(8,[24,30,33,35]),
       11:(5,[22,26]), 12:(2,[]), 13:(0,[])}
# P[8:13], R, g, t, s, C, exception cost.
ROWS = {27: ((156,225,240,210,-300),360,54,1200,804,1140,45),
        28: ((140,215,240,230,-220),360,50,1240,820,1400,44),
        29: ((148,220,240,220,-260),360,10,1220,812,1540,54)}


@cache
def floor(a, d, extra=0):
    top, caps = CAP[d]
    def term(i):
        q = 67-a+extra-top+i
        cap = caps[i] if i<len(caps) else d*min(5,14-d)
        return q+max(q,2*q-cap)
    return min(term(i) for i in range(top-extra+1))


def pay(a, d, partners, j):
    zeros = sum(h==0 for p,h,b in partners)
    plus = int(j==0 and any(h==1 and not b for p,h,b in partners))
    best = floor(a,d,zeros+plus)
    free = sorted(13-p for p,h,b in partners if h==0 or (h==1 and not b))
    for i in range(1, min(len(free),13-d)+1):
        best = max(best, floor(a,d+i)-2*sum(free[:i])+i-1)
    return (60//(13-d))*(best-floor(a,d))


def independent(a, ds, j, bad):
    k = len(ds)
    pairs = tuple(combinations(range(k),2))
    for hs in product(range(3),repeat=len(pairs)):
        # Pair intersections clipped at two. Their true sum is eta+T.
        lower = max(sum(hs),sum(ds)-a+k)
        gain = 60*lower+24*j*max(0,min(ds)-lower)
        mates = [[] for d in ds]
        for (v,w),h in zip(pairs,hs):
            mates[v].append((ds[w],h,bad[w]))
            mates[w].append((ds[v],h,bad[v]))
        yield gain+sum(pay(a,d,other,j) for d,other in zip(ds,mates))


def check(a):
    prices,R,g,t,s,C,reserve = ROWS[a]
    P = dict(zip(range(8,13),prices))
    for d in CAP:
        for w in range(14-d):
            assert (13-d-w)*(120*d-P.get(d,0))+t*(d-8)+s*w <= C+60*floor(a,d)
    for k in range(6):
        for ds in combinations_with_replacement(P,k):
            for j in range(k+1):
                need = sum(P[d] for d in ds)+g*j-R
                cap = a-k+(j if j>=2 else 0)
                h = max(0,sum(ds)-cap)
                T = max(0,sum(ds)-2*cap)
                m = max(0,sum(ds[:j])-(h if j==1 else 2*h-T))
                loss = 60*(h+T)+24*m
                if k in (2,3) and j<=1:
                    for bad in product(*[range(1+(d>=9)) for d in ds]):
                        gap=need-min(independent(a,ds,j,bad))
                        assert gap<=reserve*sum(bad)
                else:
                    assert loss>=need
    for k in range(6,14):
        for d,p in P.items():
            assert 60*(k*d-a)>=k*(p+g)-R
    beta = 2*t-8*reserve
    assert min(beta,t,s,g)>0
    return t,beta,s,g,a*C+(67-a)*R


if __name__=='__main__':
    for a in ROWS:
        print(a,check(a))
