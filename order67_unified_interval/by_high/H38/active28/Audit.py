"""Independent integer evaluation without column interpolation or option pruning."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

interval = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(interval / 'integration'), str(interval / 'active_contacts')]
from model import floor
from deletion_rows import F12, phi


def audit(m, U, w):
    """Return the least priced column value, capped above at zero."""
    assert 0 <= m <= 8 and all(type(x) is int for x in w.values())
    n, Y, B = 29 + m, 38 - m, 14 + 8*m
    P = Counter(w)
    g = phi(1)
    least = 0

    # Enumerate by ambient degree and bare degree, then by bare contacts to Y.
    positive = []
    for degree in range(6, 14):
        for b in range(degree - 4):
            h = degree - b
            classes = ['M'] if b >= 6 and m else []
            if b <= 5:
                classes.append('I')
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
                    base = P[K] + t*(P['balance'] + P[('a', *v)]) - R*P['bare']
                    base += (R if not active else -R)*P['bAA']
                    base += Y*width*P['joint'] - (28-active)*g[width]*P['phi']
                    if active:
                        base += (h-8)*(P['ext']+P['e']) + (5-b)*P['D'] + (13-degree)*P['u']
                        base -= (8*(g[width-1]-g[width]) + 100*R)*P['phi']
                    else:
                        base += h*(P['ext'] + P['S' if K == 'I' else 'T'])
                    for i in range(4, 11):
                        if t+i <= 9:
                            base += (Y-t)*(P['zero',i] + max(0,h-6)*P['zeroH',i])
                    base += (Y-t)*sum(P['fund',i] for i in range(8, degree-t+1))
                    raw = 2*R*(b-1) + h*(width-1) - L
                    inside = raw - 2*t*(R+h)
                    base += (raw-3*h)*P['rank'] + (inside-3*h)*P['cap']
                    # A credit per ordered marked-then-bare path inside C.
                    base += (raw-3*h+h*R-h*(degree == 13))*P['inc']
                    for ell in links:
                        loss = max(orientation, 2*ell)
                        score = base + (raw-loss)*P['angle'] + (inside-loss)*P['cap2']
                        score += (2*ell-3*h)*P['tri'] + t*ell*P['supply',v]
                        least = min(least, score)

    # Pure vertices and the two auxiliary scalar variables for each type.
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
            direct = 4*F12[25-d]
            extra = 18 + 4*F12[24-d]
            demand = direct if p else min(direct,extra)
            charge = P['Y'] - p*P['balance'] + max(0,d-9)*P['x'] - 28*g[2*d]*P['phi']
            charge += (2*Y*d-demand)*P['joint'] + (U-demand)*rate('sh')
            charge += p*rate('s') + t*rate('link')
            charge += 2*p*(d-1)*(P['rank']+P['angle']+P['inc'])
            charge += (2*p*(p-1)+4*left)*(P['cap']+P['cap2'])
            charge += left*(4*rate('one')-rate('diam')+4*rate('clip'))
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
                charge += min(left,zmax,(14-d)*p)*rate('zeroP')
            cost = sum(rate(key) for key in ('clip','clip2','clip3','lose','one'))
            cost -= P['rank']+P['angle']+P['inc']
            repair = P['inc'] - rate('zeroP') - 2*rate('one')
            least = min(least, charge, cost, repair)

            if not p:
                continue
            refund = (max(0,direct-extra)+p-1)//p if p <= 1+m else 0
            for v, links in positive:
                K,b,h,R = v
                if b == R:
                    continue
                score = -rate('s') - P[('a',*v)] + R*rate('min') + (b-1)*rate('raw')
                score += (R+min(R,14-d))*rate('toC')
                score += (h+R)*(rate('diam')-2*rate('one')-2*rate('clip')) - 2*h*rate('clip2')
                score += (-2*(2*b+h)+(K!='A')*refund)*(P['joint']+rate('sh'))
                if K == 'A':
                    score += (g[2*d]-g[2*d-2])*P['phi']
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
        r = q*(P['min',d,p]+P['pin',d,p]+P['diam',d,p]-2*P['clip',d,p]-2*P['one',d,p])
        r += (q+min(q,14-d))*P['toC',d,p] + (u-1)*P['raw',d,p]
        return r - P['link',d,p] - 4*u*(P['joint']+P['sh',d,p])

    for x,y in combinations_with_replacement(((d,p) for d,p in pure if d > p), 2):
        least = min(least, directed(*x,*y)+directed(*y,*x))
    return least


def private(d,p,left,B,rate,P):
    """All zero and single counts. Keep every feasible option."""
    best = 0
    for a in range((d-p)*(14-d)+1):
        for b in range(p*(14-d)+1):
            k = max(0,a-d+p) + max(0,b-p)
            for z in range(min(left-a-b, (8 if d == 11 else 3) if p else 0)+1):
                if d == 12:
                    if z and k+z > 12 or z == 3 and p < 3:
                        continue
                    conflict = comb(z+k,2)
                    mixed = z*k
                else:
                    mixed = max(0,z-3)*k
                    triples = max(0,a-2*(d-p))+max(0,b-2*p)
                    conflict = comb(z,2) - z*z//3 + mixed + triples*max(0,(k-1)//2)
                bill = (a+b+2*z)*(rate('pin')+2*rate('clip3')) - rate('full') - b*rate('priv')
                bill += (B-conflict)*rate('cnf') + (B-mixed-(13-d)*z)*rate('zk')
                if d == 12:
                    bill -= z*sum(P['fund',i] for i in range(8,min(14,k+z+2)))
                if d == 12 and z == 3:
                    bill += (24-5*k)*rate('z3') - 2*k*rate('lose')
                    for i in range(4,k+1):
                        bill -= 3*P['zero',i] + (2*k-3)*P['zeroH',i]
                else:
                    bill += min(z,(14-d)*p)*rate('zeroP')
                best = min(best,bill)
    return best
