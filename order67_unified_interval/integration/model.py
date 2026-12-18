"""Order-67 reduced noncolourable profiles. Every function uses integer arithmetic."""
from collections import Counter
from functools import cache
from typing import NamedTuple

if not __debug__:
    raise SystemExit("Enable assertions")


@cache
def cap(j):
    if not j:
        return 0
    t = cap(j-1) + 1 + j
    return t - j*t % 2


@cache
def floor(b, h, k=0, improved=True):
    d = b+h
    def repairs(j, size):
        if not improved:
            return cap(j)
        return max(2*z + min(size-z, cap(j-z)) for z in range(j+1))
    return max(0, 4*(66-d) - max(
        2*(15+(j>1))*(14-d-j) + 2*b*j + (h-k)*repairs(j,11) + k*repairs(j,10)
        for j in range(1,15-d)))


def triples():
    for d in range(6,14):
        for b in range(d+1):
            h = d-b
            if not 0 < h < 5:
                for k in (0,*range(8,h+1)):
                    yield b,h,k


class Vertex(NamedTuple):
    b: int
    h: int
    k: int
    p: int   # bare into A
    q: int   # marked into A, including k
    c: int   # bare into P = {b >= 10}


def vertices():
    for b,h,k in triples():
        for p in range(b+1):
            if h==0 and 8*p+24*(b-p) < floor(b,h):
                continue
            for q in range(k,h+1):
                for c in range(b-p+1):
                    yield Vertex(b,h,k,p,q,c)


def terms(v, a=34, s=43):
    b,h,k,p,q,c = v
    A, H, P = int(k>0), int(b>=6), int(b>=10)
    w, L = 2*b+h, floor(b,h,k)
    # Active contact supply including matched triangles, before clipping.
    raw = 2*(b-1)*p + (w-4)*k + (w-3-2*(h==5))*(q-k) - L*A
    glob = 2*b*(b+h-1)+h*(h-4)-L
    z = {10:19, 11:9, 12:3, 13:0}.get(b,0)
    F = 2*(66-b)-L//2
    limited = min(F,(14-b)*(b-p)+2*z,a-p+z,2*(a-p))
    # Half-loss lower bounds, summed separately. See Proof.md.
    local = P*max(0,8*p-limited) - A*p*c
    coupled = c*q - P*limited - A*p*c
    total = c*(q+p) + 2*P*p    # subtract 2a * P separately
    eq = (A*b-p, A*h-q, P*b-c, A*c-P*p)
    ge = (glob,raw, glob-2*local,raw-2*local, glob-2*coupled,raw-2*coupled,
          h-k-5*(h>0 and not k)-5*(h==5),
          5*(h-k)*(h>=8)-{5:5,6:4,7:1}.get(h,0),
          2*c*(b-1)-P*L,
          c*p + A*p*c - P*(2*(a-p)-limited),
          c*(b-c) + P*(2*(s-1-c)-L//2),
          c*(b-1-p) + P*(2*(a-p)-L//2),
          c*(b-c-p) + P*(2*(s+a-1-c-p)-L//2),
          c*(c-1) + P*(2*(67-s-b+c)-L//2))
    return eq, ge, total, P, w, H, A, max(0,b-9), k-8*A, A*(5-b)


def summarize(pop):
    out = Counter()
    triples_count, pure, critical = Counter(), Counter(), Counter()
    for v,n in pop.items():
        b,h,k,p,q,c = v
        _,_,_,_,w,H,A,x,e,d = terms(v)
        triples_count[f"{b},{h},{k}"] += n
        if not h:
            pure[b] += n
        if k:
            critical[k] += n
        for label,val in dict(H=H,a=A,E=e,D=d,W=w,X=x,bare=b,marked=h,
                              bareAA=A*p,markedAA=A*q,markedCut=(1-A)*q).items():
            out[label] += n*val
    out.update(r=67-out['H']-out['a'], T=out['a']+out['E'])
    return dict(**out, profiles=dict(triples_count), pure=dict(pure), critical=dict(critical))


THETA = (0,)*10+(6,16,30,44)


def penalty(w):
    return (THETA[w//2]+THETA[(w+1)//2])//2


def column(v, a, s=None):
    """For unknown s, weaken favourable s terms at 43 and adverse ones at 0."""
    eq, ge, t, P, w, H, A, x, e, d = terms(v,a,43 if s is None else s)
    if s is None:
        ge = ge[:-1]+(ge[-1]+86*P,)
    ge += (ge[1]-2*t+4*a*P,ge[0]-2*t+4*a*P)
    return (1,H,A,e,d,x,P,*eq,*ge,w,29*w-penalty(w))
