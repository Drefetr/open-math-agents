"""Generate incidence columns at reduced H=38, a=28. No LP solver."""
from pathlib import Path
import sys
from functools import cache

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT/'inactive_recurrence/round5'))
sys.path.insert(0, str(ROOT/'by_high/H37'))
from System import table
from Stars import options
from deletion_rows import F12, phi

if not __debug__:
    raise SystemExit("Enable assertions")

TOTALS = ('e', 'D', 'x', 'S', 'T', 'u', 'ext')
g = phi(1)
assert min(g[w-2]-g[w] for w in range(2,22)) == 100

@cache
def due(d, p):
    return min(4*F12[66-d-i-41] + 18*i for i in range(1 + (p == 0)))

def private(d,p,n,B):
    for delta,j,cost,z,k,zk in options(d,p,n):
        f = {('full',d,p):-1, ('pin',d,p):delta, ('clip3',d,p):2*delta,
             ('priv',d,p):-j, ('cnf',d,p):B-cost, ('zk',d,p):B-zk-z*(13-d),
             ('zeroP',d,p):min(z,(14-d)*p)}
        if d == 12 and z:
            for i in range(8, min(13,k+z+1)+1):
                f['fund',i] = -z
            if z == 3:
                f['zeroP',d,p] = 0
                f['z3',d,p] = 24-5*k
                f['lose',d,p] = -2*k
                for i in range(4,k+1):
                    f['zero',i] = -3
                    f['zeroH',i] = -(2*k-3)
        yield f

def columns(m,U):
    n,Y,B = 29+m,38-m,14+8*m
    rows,eq = table(m,1,U,B,38)
    eq.update(TOTALS)
    for v,f in rows:
        tag = v[0]
        if tag in ('A','I','M'):
            eq.add(('supply',v))
        elif tag == 'Y' and v[1] == 11:
            eq.add(('full',*v[1:]))
    yield eq
    for v,f in rows:
        tag = v[0]
        if tag == 'full':
            continue
        for key in ('B','upper','strict','cap','phi'):
            f.pop(key,None)
        w = f.pop('width',0)
        if tag in ('A','I','M'):
            _,b,h,R = v
            t = b-R
            rank = f.pop('rank',0)
            # Direct repairs and reversed bare-spoke collisions.
            f['inc'] = rank + h*R - h*int(b+h == 13)
            f['joint'] = Y*w
            f['phi'] = -(28-int(tag == 'A'))*g[w]
            if tag == 'A':
                f['phi'] -= 8*(g[w-1]-g[w]) + 100*R
            for i in range(8,14):
                if h+R >= i:
                    f['fund',i] = Y-t
            lost = 4*h - (8 if tag == 'A' else 10)
            if h <= 10:
                lost = min(lost,3*h+h%2)
            lo = max(h,10) if tag == 'A' else h
            hi = (h-1)**2//4+1
            for L in sorted({lo,hi,lost//2}):
                if lo <= L <= hi:
                    f['angle'] = rank+3*h-max(2*L,lost)
                    f['supply',v] = t*L
                    yield f.copy()
            continue
        if tag == 'Y':
            _,d,p = v
            f['inc'] = f.pop('rank',0)
            f['joint'] = Y*w-due(d,p)
            f['phi'] = -28*g[w]
            f['sh',d,p] = U-due(d,p)
            f['diam',d,p] = -(n-p)
            f['one',d,p] = 4*(n-p)
            if d >= 10:
                f['needM',d,p] = -max(0,d+p-17)
            if d in (11,12):
                f['full',d,p] = 1
                f['pin',d,p] = -2*(n-p)
                f['clip3',d,p] = 0
                yield from private(d,p,n,B)
            else:
                f['zeroP',d,p] = min(n-p,{10:17,13:0}.get(d,n),(14-d)*p)
        elif tag == 'cost':
            _,d,p = v
            f['inc'] = f.pop('rank')
            f['one',d,p] = 1
            yield {'inc':1, ('one',d,p):-2, ('zeroP',d,p):-1}
        elif tag == 'C':
            _,d,p,K,b,h,R = v
            f['one',d,p] = -2*(R+h)
            f['diam',d,p] = R+h
            if d >= 10 and K == 'M':
                f['needM',d,p] = 1
            if K == 'A':
                f['phi'] = g[2*d]-g[2*d-2]
            refund = 0
            if K != 'A' and p <= m+1:
                refund = (due(d,p)-due(d,0)+p-1)//p
            f['sh',d,p] = f['joint'] = -2*(2*b+h)+refund
            if d in (11,12):
                f['pin',d,p] = R
                f['priv',d,p] = min(14-d,R)
                f['clip3',d,p] = -2*h
                f['zk',d,p] = (13-d)*h
            for L in (max(h,10) if K == 'A' else h,(h-1)**2//4+1):
                if d in (11,12):
                    f['cnf',d,p] = L-R
                f['supply',(K,b,h,R)] = -L
                yield f.copy()
            continue
        else:
            assert tag == 'edge'
            _,d,p,k,q = v
            f['joint'] = -4*(k+d)
            for x,y,z in ((d,p,q),(k,q,p)):
                f['diam',x,y] = f.get(('diam',x,y),0)+z
                f['one',x,y] = f.get(('one',x,y),0)-2*z
        yield f

def price(m,U,w):
    cols = columns(m,U)
    eq = next(cols)
    assert all(type(x) is int and (k in eq or x<=0) for k,x in w.items())
    seen = set(eq)
    worst = 0
    count = 0
    for col in cols:
        count += 1
        seen.update(col)
        worst = min(worst, sum(x*w.get(k,0) for k,x in col.items()))
    assert set(w) <= seen
    return worst,count
