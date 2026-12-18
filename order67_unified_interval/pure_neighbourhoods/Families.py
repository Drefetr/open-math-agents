"""Exact four-class contact inequalities. All coefficients are integers."""

from functools import lru_cache
from Width import donor

PRICES = (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40)


@lru_cache(None)
def local_prices(b, r):
    g = [donor(b, j) if b >= 10 else 2*(b-9+(b-r if b <= 5 else 0))*j
         for j in range(r+1)]
    return [max(v-w*(r-j) for j,v in enumerate(g)) for w in PRICES]


def profiles():
    for b in range(14):
        for r in range(min(b, {10:7, 11:6, 12:5, 13:4}.get(b,b))+1):
            for s in range(b-r+1):
                for u in range(b-r-s+1):
                    yield b, r, s, u


def eligible(profile, N):
    b, r, s, u = profile
    return s <= N - (b == 13) and (b > 5 or N <= s + 4*r + 12*(b-r))


def column(H,N,profile):
    b,r,s,u=profile
    t=b-r
    low=int(b<=5)
    high=1-low
    p=int(b==13)
    y=int(b==12)
    o=high-p-y
    L=67-H
    c=(low,p,y,o)
    w=(r,s,u,t-s-u)
    # Equalities for totals and all six pairs of classes.
    rows=[high,low,p]
    rows += [c[i]*w[j]-c[j]*w[i] for i in range(4) for j in range(i+1,4)]
    # Low degree debt
    rows += [low*(5-b), 5*low-r, -low*r]
    floor13=99+(0,0,1,3,3)[r] if p else 0
    # P -> each union of classes. Require raw, private, clipped-to-three.
    for subset in range(1,16):
        g=sum(c[i] for i in range(4) if subset>>i&1)
        z=sum(w[i] for i in range(4) if subset>>i&1)
        m=(subset>>1)&1
        supply=s*(z-m)
        pairs=N*g-p*(m+z)
        rows.extend([supply+min(s,supply)-2*pairs,
                     s*(b-1)-supply+3*pairs-floor13,
                     5*(s*(b-1)-supply)+14*pairs-493*p])
    # D, large other and all large high roots to lows and all vertices.
    zmax={10:17,11:8,12:3,13:0}.get(b,0)
    deficit={10:50+(t>6),11:36+(t>6),12:25,13:13}.get(b,100)
    need=max(0,2*(L-r)-deficit)
    raw={10:61+(t<=4),11:73,12:82,13:floor13}.get(b,0)
    for donors,root,limit in ((u,y,2),(t-s-u,o*(b>=10),4),(t,high*(b>=10),4)):
        rows += [donors*(b-1)-root*raw,donors*r-root*need,
                 donors*(r+min(r,limit))-root*2*(L-r-zmax),
                 donors*(r+low*min(r,limit))-root*(2*(L-r-zmax)-(14-b)*t)]
    # D -> P, complement, low plus P
    rows += [u*s-y*(N-s),u*(b-1-s)-y*(82-2*(N-s)),
             u*(r+s)-y*(82-2*(H-N-1-t+s))]
    # L endpoints need bare common neighbours for all external P.
    for j in range(0,13):
        rows.append(r*max(0,s-j)-low*max(0,N-s-b*j))
    # Neighbours cannot share a member of P.
    for i in range(4):
        for j in range(i,4):
            rows.append((c[i]*w[j]+c[j]*w[i])*(N-2*s))
    # Low demand distributed by recipient, pricing saturated anchors.
    for j in range(2,8):
        # each x needs >=2(L-r)-k*(b-r)-2*z minus singleton credit at low anchors
        for i in (1,2):
            root=c[i]
            q=w[i]
            minreq=2*(L-r-zmax)-(14-b)*t
            rows.append(q*high*max(0,r-j)+q*low*(r+min(i,r))-root*max(0,minreq-j*t))
            rows.append(q*high*max(0,r-j)+q*low*r-root*max(0,need-j*t))
    # D to D, D plus lows, and D plus lows plus P. Price the square by tangents.
    for z, size in ((u, 0), (u+r, L), (u+r+s, L+N)):
        supply = u*(z-1)
        for j in (12, 18, 24, 30, 36, 42):
            pairs = y*(size+2*j-1-z)
            rows += [supply+min(2*u, supply) - 2*pairs + 6*y, supply-2*pairs+26*y]
    # Active-to-pure clipping. Inactive low neighbours use a single
    # shared allowance. The other two variants use joint paths into P or P+D.
    rows.extend(local_prices(b,r))
    for c,root in ((s,p),(s+u,p+y)):
        rate = 2*(b-9-c)-20*root
        rows.extend(4*L*root+r*max(rate,-w) for w in PRICES)
    return rows


def rhs(H,N,E,internal,a=None):
    L = 67-H
    def active(offset):
        cost = 11*E-6*L+2*max(0,E-L)
        slope = 6+offset
        if a is not None:
            return [11*E-6*a+2*max(0,E-a)+(offset-5*w)*(L-a) for w in PRICES]
        return [cost + min(0,slope-5*w)*(L-24) for w in PRICES]
    return [H,67-H,N]+[0]*6+[E,E,-internal]+[0]*107+[
        -2*j*j for _ in range(3) for j in (12,18,24,30,36,42) for _ in range(2)] + active(0) + active(4*N)*2


# E is the excess in the union R. The order-24 transfer gives E>=20 at
# H=43 and at most 108 ambient edges on those 24 vertices.
def baseline(H):
    return (20, 4) if H == 43 else (14, 5*(67-H)-14)


def objectives(profile):
    b = profile[0]
    return (max(0,b-9), int(b==12), int(b>=11), int(b==11))
