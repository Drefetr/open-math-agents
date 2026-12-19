"""Integer comparison, restoration and exchange bounds at 42 highs."""
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]/'active_contacts'))
from deletion_rows import F12
from contacts import budget

HIGH = (0,5,6,7)


def demand(q,B):
    # Rows from Caps, Nineteen, Restore67, Bare7, RestoreOne and Restore8, RestoreExtra.
    if B <= 3:
        if q >= 8:
            return 3*q-5-min(B,2)
        return ([0]*5+[(7,6,6,5)[B],12-B,(15,15,14,11)[B]])[q]
    w = [0]*5+[7-B,12-B,14-B,16-B,18-B,21-B,22-B,24-B,25-B]
    return max([0]+[w[t]+(q-t)*((w[t]+t-1)//t)
                    for t in range(5,q+1)])


def delta(b,k,h,j):
    # Index i means residual order 66-i, after the one-vertex deletion.
    shift = int(not k or j>0)
    marked = h-int(j>0)
    low = b+shift
    T = min(F12[25-low-i]+F12[25-low-marked+i] for i in range(marked+1))
    w = 2*b+h
    return w*(b-k+j)+b*(h-j)-21*w+T+8*(j>0)+7*(not k)


@cache
def generic(k,j):
    best = 10**6
    for ds in combinations_with_replacement(range(8,13), k):
        cap = 25-k+(j if j>=2 else 0)
        mass = sum(ds)
        eta = max(0,mass-cap)
        T = max(0,mass-2*cap)
        cost = 55-sum(25 if v==8 else 55 for v in ds)
        cost += 30*(eta+T)+12*max(0,sum(ds[:j])-2*eta+T)
        best = min(best,cost)
    return best


def bill(k,j,B,n):
    if j==0 and k in (2,3):
        return 0 if k==2 else 70
    x = generic(k,j)
    if n==1 and j in (5,6):
        x = max(x,58+(412 if j==5 else 597))
    return x


@cache
def columns(B,n):
    out = []
    for h in HIGH:
        if h and not n:
            continue
        for b in range(6,14-h):
            for j in range(max(0,h-n+1) if h else 0,h+1):
                for k in range(j,b+j+1):
                    if not h and b>=10 and k>17-b:
                        continue
                    q = b+h-k
                    l = max(0,25-13*k,demand(q,B))
                    p = max(l,2*(25-k)-budget(25,b,k)) if not h and b>=10 else l
                    out.append((h, (delta(b,k,h,j),l-k*q,p-k*q,bill(k,j,B,n),
                                    int(k<=2),k,j,max(0,b-9))))
    return out


def rhs(e,D,B,u):
    c = D-e-u
    K = 125-e-2*B-u
    return (7200+e+36*B-16*u-3*c,0,8*B,
            20185-665*(e+2*B)-455*u+120*B,
            18 if B==0 and e+u>=25 else 22 if B<=1 else 27 if B<=3 else 42,
            K,c)


WEIGHTS = ((0, 0, 1, 0, 2, 12, -5, -6),
 (3, 37, 11, 0, 0, 552, 0, 0),
 (0, 3, 4, 0, 14, 84, -21, -28),
 (0, 0, 1, 0, 2, 12, -3, -6),
 (2, 0, 17, 0, 34, 252, -87, -75),
 (22, 0, 91, 0, 0, 1256, 0, 570),
 (0, 0, 1, 0, 2, 12, -5, -7),
 (0, 0, 1, 0, 2, 12, -3, -7),
 (9, 0, 0, 1, 0, 140, -197, 234),
 (14, 0, 44, 0, 13, 789, -309, 0),
 (678, 0, 0, 25, 0, 10597, -9872, 17628),
 (56, 189, 11, 0, 0, 2944, -1096, 1456),
 (14, 0, 197, 0, 189, 2495, 0, 0),
 (0, 0, 3, 0, 6, 36, -15, -13),
 (0, 0, 1, 0, 0, 10, -4, -10),
 (0, 0, 1, 0, 0, 10, -1, -6),
 (24, 203, 34, 0, 0, 2946, -1380, 324),
 (0, 0, 1, 0, 2, 11, -7, -9),
 (114, 0, 0, 14, 0, 1924, -2767, 2736),
 (56, 259, 5, 0, 0, 3680, -1440, 1344),
 (7, 110, 44, 0, 308, 2016, -882, -154),
 (7, 90, 22, 0, 112, 1400, -567, 0),
 (21, 407, 202, 0, 1218, 7812, -4641, -952),
 (1, 0, 29, 0, 58, 372, -192, -55),
 (7, 44, 5, 0, 0, 658, -259, 119),
 (56, 332, 11, 0, 0, 4438, -1701, 1260),
 (0, 0, 1, 0, 0, 10, -3, -6),
 (0, 0, 0, 1, 0, 0, 0, 0),
 (0, 0, 0, 1, 0, 0, -56, 0),
 (0, 0, 0, 1, 0, 0, -100, 0),
 (0, 0, 0, 1, 0, 0, -150, 0),
 (0, 0, 0, 1, 0, 0, -200, 0),
 (0, 0, 0, 1, 0, 0, -250, 0),
 (0, 0, 0, 1, 0, 0, -360, 0))


def verify():
    assert F12[11:20] == (190,201,213,225,237,250,261,275,289)
    for w in WEIGHTS:
        assert len(w)==8 and min(w[:5])>=0
    for d in range(8,13):
        for r in range(d-7):
            for s in range(14-d):
                for j in range(14-d-s):
                    b = 13-d-s+r-j
                    w = 13-s+b
                    value = w*(13-d-s-j-21)+b*j
                    assert value >= -288-(d-8-r)-18*r+16*s+3*j
    table = [(3*a+37*l+11*p+552*k,h) for h,(a,l,p,_,_,k,j,x) in columns(0,42)]
    m = [min(z for z,t in table if t==h) for h in HIGH]
    assert m == [1830,1914,1944,1974]
    assert 3*7200+552*125-42*1830==13740 < 549*26
    print('High minima',m)


@cache
def prices(B,n):
    rows = []
    for w in WEIGHTS:
        scores = [(h,t[5],sum(a*x for a,x in zip(w,t))) for h,t in columns(B,n)]
        low = {h:min((v for t,k,v in scores if h==t),default=0) for h in HIGH}
        rem = tuple(min(v-low[h] for h,t,v in scores if min(4,t)==k) for k in range(5))
        slope = min((v-low[h]-rem[4])//(k-4) for h,k,v in scores if k>4)
        rows.append((w,tuple(low[h] for h in HIGH),(*rem,slope)))
    return rows


@cache
def with_contacts(B,n,K,c):
    if B>=4:
        return [(w,base,0) for w,base,_ in prices(B,n)]
    cuts = []
    for pop in populations.get((B,K),()):
        a,b,d,f,g = pop
        extra = K-b-2*d-3*f-4*g
        if c<=3*n+min(g,n)+extra:
            cuts.append((*pop,extra))
    if not cuts:
        return None
    result = []
    for w,base,rem in prices(B,n):
        i,j,k,l,m,t = rem
        cost = min(i*a+j*b+k*d+l*f+m*g+t*extra for a,b,d,f,g,extra in cuts)
        result.append((w,base,cost))
    return result


populations = {}


def load(path):
    import csv
    with_contacts.cache_clear()
    populations.clear()
    with open(path) as f:
        for row in list(csv.reader(f))[1:]:
            B,K,*counts = map(int,row)
            assert 0<=B<=3 and min(counts)>=0 and sum(counts)==42
            mass = sum(k*m for k,m in enumerate(counts))
            assert mass<=K<=mass+9*counts[-1]
            populations.setdefault((B,K),[]).append(counts)
    assert [min(K for b,K in populations if b==B) for B in range(4)]==[104,101,98,89]


def filter_bits(e,D,B,u,f,g,h,mask):
    assert populations and D<=60 and 16<=e<=28
    n = f+g+h
    a,b,p,t,z,K,c = rhs(e,D,B,u)
    assert 450-D-u-2*K>150
    rows = with_contacts(B,n,K,c)
    if rows is None:
        return 0
    lo,hi = 0,168
    for (i,j,k,l,m,s,r,x),(v,v5,v6,v7),cost in rows:
        diff = (42-n)*v+f*v5+g*v6+h*v7+cost-(i*a+j*b+k*p+l*t+m*z+s*K+r*c)
        # diff <= x*X
        if x>0:
            lo=max(lo,-((-diff)//x))
        elif x<0:
            hi=min(hi,diff//x)
        elif diff>0:
            return 0
        if lo>hi:
            return 0
    return mask & ((1<<(hi+1))-(1<<lo))


if __name__=='__main__':
    verify()
