"""Independent integer evaluation without column interpolation or option pruning."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

interval = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(interval / 'integration'), str(interval / 'active_contacts')]
from model import floor
from deletion_rows import F12
sys.path.insert(0,str(interval/'by_high/H36'))
from Terminal import T11
from functools import cache
rates = 0,100,175,270


@cache
def lower(n,k,beta):
    # Recompute from the imported Ramsey tables.
    result = 1000*F12[n-41]
    if n >= 52 and beta:
        vals = {d:2*T11[n-1-d]-(n-2*d)*d for d in range(13) if n-1-d in T11}
        for i in vals:
            v = vals[i] - vals.get(i+1,vals[i])
            if v <= 0:
                continue
            y = min(1000*(a+v*d) for d,a in vals.items())
            c = min(1000*(a+v*d)+2*beta*v*d for d,a in vals.items())
            result = max(result,(n*y+k*(c-y))//(2*v))
    return result


def audit(m,U,V,B,w,scale):
    """Independent of Host and System.table. Adapted from H38/spanning/Scalar."""
    n, Y = 28+m,39-m
    P = Counter(w)
    least = 0

    # Enumerate by ambient degree and bare degree, then by bare contacts to Y.
    positive = []
    for degree in range(6, 14):
        for b in range(degree - 4):
            h = degree - b
            classes = ['M'] if b >= 6 and m else []
            if b <= 5:
                if h >= 8:
                    classes.append('A')
            for K in classes:
                active = K == 'A'
                L = floor(b, h, 8 * active)
                width = degree + b
                links = range(max(h, 10 * active), (h-1)**2 // 4 + 2)
                orientation = 4*h - (8 if active else 10)
                if h <= 10:
                    orientation = min(orientation, 2*((3*h+1)//2))
                for t in range(b+1):
                    R = b - t
                    v = K, b, h, R
                    positive.append((v, links))
                    base = P[K] + t*(P['balance'] + P[('a', *v)]) - R*(scale+P['B'])
                    base += Y*width*sum((1000+2*i)*P['sum',i] for i in rates)
                    if active:
                        base += (h-8)*(P['ext']+P['e'])+(5-b)*P['D']+(13-degree)*P['u']
                    else:
                        base += h*(P['ext']+P['T'])
                    for i in range(4, 11):
                        if t+i <= 9:
                            base += (Y-t)*(P['zero',i] + max(0,h-6)*P['zeroH',i])
                    base += (Y-t)*sum(P['fund',i] for i in range(8, degree-t+1))
                    raw = 2*R*(b-1) + h*(width-1) - L
                    route = 8*R+6*min(R,m)+17*h+3*min(h-8*active,m)-L
                    if active:
                        route -= 4 if h==8 else int(h==9)
                    for ell in links:
                        score = base + (raw-max(orientation,2*ell))*P['angle']
                        score += (2*ell-3*h)*P['tri'] + t*ell*P['supply',v]
                        least = min(least,score+(route-2*ell)*P['local',v])

    pure = []
    for d in range(6, 14):
        for t in range(d+1):
            p = d-t
            if t >= Y or (d >= 10 and d+p > 17+m):
                continue
            if 24*t + 8*p + 6*min(m,p) < floor(d,0):
                continue
            pure.append((d,p))
            def rate(name):
                return P[name,d,p]

            left = n-p
            zmax = {10:17, 11:8, 12:3, 13:0}.get(d,n)
            shortfall = min(2*left, left+zmax, {10:51,11:37,12:25+(m>0),13:13}.get(d,2*n))
            charge = P['Y']-p*P['balance']+max(0,d-9)*P['x']
            charge += p*rate('s')+t*rate('link')+2*p*(d-1)*P['angle']
            charge += left*(4*rate('clip')-rate('diam'))
            charge += (sum(13-d+i for i in range(1,p+1))-left)*rate('users')
            charge += (shortfall-2*left)*rate('min') + 2*shortfall*rate('clip2')
            charge += 2*(zmax-left)*rate('toC') - 2*left*rate('pin')
            if d >= 10:
                gamma = 3 if p-m >= 3 else int(p-m == 2)
                charge -= {10:61,11:73,12:82,13:99+gamma}[d]*rate('raw')
                charge -= max(0,d+p-17)*rate('needM')
            if d in (11,12):
                charge += rate('full')
                least = min(least, private(d,p,left,B,rate,P))
            else:
                charge += (2*zmax+(14-d)*t)*(rate('pin')+2*rate('clip3'))
            refund = 0
            for i in rates:
                demand = 4*lower(66-d,left,i)
                extra = 4*lower(65-d,left-1,i)+18*(1000+2*i)
                saving = max(0,demand-extra) if p<=m else 0
                charge += (2000*Y*d-demand+saving)*P['sum',i]
                charge += (1000*U+2*i*V-demand+saving)*P['root',d,p,i]
                refund += (saving//max(1,p))*(P['sum',i]+P['root',d,p,i])
            cost = sum(rate(key) for key in ('clip','clip2','clip3','lose'))-P['angle']
            least = min(least,charge,cost)
            if not p:
                continue
            for v, links in positive:
                K,b,h,R = v
                if b == R:
                    continue
                score = -rate('s') - P[('a',*v)] + R*rate('min') + (b-1)*rate('raw')
                score += (R+min(R,14-d))*rate('toC')
                score += (h+R)*(rate('diam')-2*rate('clip'))-2*h*rate('clip2')
                score += 2*(d-1)*P['local',v]
                for i in rates:
                    score -= (2000*(2*b+h)+4*i*(b+h+R))*(P['sum',i]+P['root',d,p,i])
                if K=='A':
                    score -= refund
                if K == 'M' and d >= 10:
                    score += rate('needM')
                slope = -P['supply',v]
                if d in (11,12):
                    score += R*(rate('pin')-rate('cnf')) + min(R,14-d)*rate('priv')
                    score += h*((13-d)*rate('zk')-2*rate('clip3'))
                    if d == 12:
                        score += (h-3)*rate('z3')
                    slope += rate('cnf')
                else:
                    score += 2*R*rate('pin') + 2*(R-h)*rate('clip3')
                for ell in links:
                    least = min(least,score+ell*slope)

    def directed(d,p,u,q):
        r = q*(P['min',d,p]+P['pin',d,p]+P['diam',d,p]+P['users',d,p]-2*P['clip',d,p])
        r += (q+min(q,14-d))*P['toC',d,p]+(u-1)*P['raw',d,p]
        for i in rates:
            r -= (4000*u+4*i*q)*(P['root',d,p,i]+P['sum',i])
        return r-P['link',d,p]

    for x,y in combinations_with_replacement(((d,p) for d,p in pure if d > p), 2):
        least = min(least, directed(*x,*y)+directed(*y,*x))
    return least


def private(d,p,left,B,rate,P):
    """All zero and single counts. Keep every feasible option."""
    best = 0
    for a in range((d-p)*(14-d)+1):
        for b in range(p*(14-d)+1):
            k = max(0,a-d+p) + max(0,b-p)
            maxz = 0 if not p else 3 if d==12 else 5 if p<=2 else 7 if p==3 else 8
            for z in range(min(left-a-b,maxz)+1):
                if b+z > sum(13-d+i for i in range(1,p+1)):
                    continue
                if d == 12:
                    if z and k+z > 12 or z == 3 and p < 3:
                        continue
                    conflict = comb(z+k,2)
                    mixed = z*k
                else:
                    triples = max(0,a-2*(d-p))+max(0,b-2*p)
                    assert 2*triples<=k
                    u = max(0,z-3)
                    mixed = u*(k-2*triples)+triples*max(z,2*u)
                    conflict = max(comb(z,2)-z*z//3,comb(z,2)-3*z//2)
                    conflict += mixed + max(0,triples*(k-1-triples))
                bill = (a+b+2*z)*(rate('pin')+2*rate('clip3')) - rate('full') - b*rate('priv')
                bill += (B-conflict)*rate('cnf') + (B-mixed-(13-d)*z)*rate('zk')
                if d == 12:
                    bill -= z*sum(P['fund',i] for i in range(8,min(14,k+z+2)))
                if d == 12 and z == 3:
                    bill += (24-5*k)*rate('z3') - 2*k*rate('lose')
                    for i in range(4,k+1):
                        bill -= 3*P['zero',i] + (2*k-3)*P['zeroH',i]
                best = min(best,bill)
    return best
