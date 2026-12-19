"""Pair the original exterior at both pre-completion signs, including promotions.
Arithmetic only. See Joint.md for the charging argument and the relaxations.
"""
from functools import cache
from itertools import product
from Zero import exact, F12

if not __debug__:
    raise RuntimeError('Enable assertions')

# (active bare price, width slope, zero price, crossing charge). Use both the original
# width bound and a bound in terms of the completed excess sum.
PRICES = ((88,44,500,0), (96,44,460,20), (88,45,460,44), (88,48,460,88), (96,43,520,96))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def pattern(c, n):
    if not n:
        assert not c
        return ()
    if n == 1:
        assert 5 <= c <= 9
        return (c,)
    assert (n,c) == (2,9)
    return (5,6)


@cache
def atoms(h, old, left, right):
    # old = originally inactive. left and right = inactive after completion.
    # A zero marked degree at completion forces promotion of any old low.
    if (left or right) and (not h or not old):
        return ()
    out = set()
    for b0 in (range(6) if old else range(6,14-h)):
        for h0 in range(h,14-b0):
            if h0 == 1:
                continue
            for pos in range(h0-h+1):
                neg = h0-h-pos
                if not h and pos > neg and (neg <= 1 or h0 <= 4):
                    continue
                x, y = b0+pos, b0+neg
                # Each final bare degree can be raised independently.
                # Store the largest available inactive deficits.
                if max(x, 6*(1-left)) > 13-h or max(y, 6*(1-right)) > 13-h:
                    continue
                if (left and x>5) or (right and y>5):
                    continue
                out.add((b0, x, y))
    return tuple(sorted(out))


@cache
def profile(a,L,h,j,b):
    # Pre-completion pure charges use only the basic contact floor.
    w = 2*b+h
    out = []
    for p in range(b+1):
        val = exact(a,w,p,j)
        if not h and p:
            m = a-p
            rev = 0
            if b >= 10:
                z = (17,8,3,0)[b-10]
                rev = max(0,2*m-min(195-14*b,m+z,(14-b)*b+2*z))
            val -= 2*((2*(F12[25-b]-F12[24-b])-18)*m+L+8*p+2*rev)
        out.append(val)
    return tuple(out)


@cache
def vertex(a,L,h,j,b0,x,y,extraP,extraN):
    # The common p0 is taken as large as possible to minimise the
    # nonnegative charge for changed crossings. Check both edit caps.
    left, right = profile(a,L,h,j,x), profile(a,L,h,j,y)
    out = []
    choices=[(l+r,p+q,(not h+p)+(not h+q),p+q-2*min(p,q,b0))
             for p,l in enumerate(left) for q,r in enumerate(right)
             if p-min(p,q,b0)<=min(extraP,x-b0) and q-min(p,q,b0)<=min(extraN,y-b0)]
    for lam,g,pi,charge in PRICES:
        val = max(s+lam*k-pi*zeros-charge*changed for s,k,zeros,changed in choices)
        out.append(val-g*a*(2*x+2*y+2*h))
        out.append(val-2*g*a*(max(0,x-9)+max(0,y-9)))
    return tuple(out)


ZERO = (0,)*(2*len(PRICES))


def merge(tab, key, scores):
    if key not in tab:
        tab[key] = scores
    else:
        tab[key] = tuple(map(max, tab[key], scores))


def add(x,y):
    return tuple(i+j for i,j in zip(x,y))


@cache
def local(a,L,h,j,old,left,right,q,v):
    out = {}
    for b0,x,y in atoms(h,old,left,right):
        vec = vertex(a,L,h,j,b0,x,y,q,v)
        merge(out,(max(0,5-b0),left*(5-max(x,6-h)),right*(5-max(y,6-h))),vec)
    return out


def join(tab, group):
    out = {}
    for (t,l,r), f in tab.items():
        for (u,s,v), g in group.items():
            merge(out,(t+u,l+s,r+v),add(f,g))
    return out


@cache
def pure_pool(a,L,count,q,v):
    if not count:
        return {(0,0,0):ZERO}
    return join(pure_pool(a,L,count-1,q,v),local(a,L,0,0,1,0,0,q,v))


@cache
def signatures(a,e,c,n,R,S,q,v):
    """Maxima per (original support mask, final masks, deficit triple).
    Bit j of each support mask indexes the j-th labelled mixed vertex.
    """
    L=e+c
    hs=pattern(c,n)
    high=local(a,L,0,0,0,0,0,q,v)[0,0,0]
    out=[]
    for old,l,r in product(range(1<<n),repeat=3):
        if (l|r)&~old or l.bit_count()!=R or r.bit_count()!=S:
            continue
        count=old.bit_count()
        if count>34-a:
            continue
        group=pure_pool(a,L,34-a-count,q,v)
        for j,h in enumerate(hs):
            group=join(group,local(a,L,h,h-int(n==2),old>>j&1,l>>j&1,r>>j&1,q,v))
        base=tuple((33-n+count)*x for x in high)
        out.append((old,l,r,tuple((key,add(base,val)) for key,val in group.items())))
    return out


@cache
def active(a,e,c,d):
    # K = sum of active width shortfalls in this signed host.
    K=2*d-e-c
    assert K>=e+c
    return tuple(-(a-1)*(84*a+58*K)-58*(8*a+e)+8*c-lam*(5*a-d)+(8 if a>=27 else 13)*pi
                 for lam,g,pi,charge in PRICES)


@cache
def outcomes(a,e,c,n,R,S,q,v,ds,dt,U,mask0,mask1,mask2,zsum):
    """Return all surviving original debt bits by promotion pattern and
    paired X-sum lower bound. The two final masks are outer filters.
    """
    res={}
    base=tuple(y-2*(116-lam)*zsum+charge*(q+v)
               for (lam,g,pi,charge),y in zip(PRICES,add(active(a,e,c,ds),active(a,e,c,dt))))
    budget=2*U-2*(18*a+e+c-ds-dt)
    for old,left,right,pool in signatures(a,e,c,n,R,S,q,v):
        for (t,l,r),scores in pool:
            if not (mask0>>t&1) or not mask1&((2<<l)-1) or not mask2&((2<<r)-1):
                continue
            lo=0
            for i,(_,g,_,_) in enumerate(PRICES):
                if base[i]+scores[2*i]+g*a*budget < 0:
                    break
                lo=max(lo,-((base[i]+scores[2*i+1])//(2*g*a)))
            else:
                k=(old,left,right,t,mask1&((2<<l)-1),mask2&((2<<r)-1))
                res[k]=min(lo,res.get(k,lo))
    return tuple(sorted(res.items()))
