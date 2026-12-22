"""Integer certificate columns at reduced H=39 with all 28 lows common."""
from pathlib import Path
from functools import cache
import sys

if not __debug__:
    raise SystemExit("Enable assertions")

here = Path(__file__).resolve().parent
interval = here.parents[2]
sys.path.insert(0, str(here.parents[1]/'H36'))
from Terminal import tangent
sys.path.insert(0, str(interval/'inactive_recurrence/round5'))
from System import table, floor

rates = (0,100,175,270)

@cache
def fee(d,p,n,beta,m):
    def f(i):
        return 4*tangent(66-d-i,n-p-i,beta) + i*(18000+36*beta)
    return f(0), min(f(0),f(1)) if p<=m else f(0)

def options(d,p,n):
    t = d-p
    for z in range(1+(0 if p==0 else 3 if d==12 else 8)):
        if d==11 and (p<=2 and z>=6 or p==3 and z==8):
            continue
        if d==12 and z==3 and p<3:
            continue
        for i in range((14-d)*t+1):
            for j in range((14-d)*p+1):
                if i+j+z>n-p or z+j>p*(27-2*d+p)//2:
                    continue
                k = max(0,i-t)+max(0,j-p)
                if d==12:
                    if z and k+z>12 or z==3 and k>9:
                        continue
                    cost = (z+k)*(z+k-1)//2
                    mixed = z*k
                else:
                    a = max(0,i-2*t)+max(0,j-2*p)
                    u = max(z-3,0)
                    mixed = k*u + a*max(0,z-2*u)
                    cost = max(0,z*(z-1)//2-z*z//3,(z*(z-4)+1)//2)
                    cost += mixed + a*max(0,k-a-1)
                yield 2*z+i+j,j,cost,z,k,mixed

def private(d,p,n,B):
    for delta,j,cost,z,k,zk in options(d,p,n):
        f = {('full',d,p):-1, ('pin',d,p):delta, ('clip3',d,p):2*delta,
             ('priv',d,p):-j, ('cnf',d,p):B-cost, ('zk',d,p):B-zk-z*(13-d)}
        if d==12 and z:
            for a in range(8,min(13,k+z+1)+1):
                f['fund',a] = -z
            if z==3:
                f['z3',d,p] = 24-5*k
                f['lose',d,p] = -2*k
                for a in range(4,k+1):
                    f['zero',a] = -3
                    f['zeroH',a] = -(2*k-3)
        yield f

def columns(m,U,V,B):
    n,Y = 28+m,39-m
    rows,eq = table(m,0,U,B,39)
    eq.update(('e','D','x','T','u','ext'))
    for v,_ in rows:
        if v[0] in ('A','M'):
            eq.add(('supply',v))
        if v[0]=='Y' and v[1]==11:
            eq.add(('full',*v[1:]))
    yield eq
    for v,f in rows:
        tag = v[0]
        if tag=='full':
            continue
        f = {k:w for k,w in f.items() if k not in
             ('upper','width','phi','strict','cap','rank') and k[0]!='sh'}
        if tag in ('A','M'):
            _,b,h,R = v
            t = b-R
            k = 8 if tag=='A' else 0
            base = 2*R*(b-1)+(2*b+h-1)*h-floor(b,h,k)
            raw = 8*R+6*min(m,R)+17*h+3*min(m,h-k)-floor(b,h,k)
            if k:
                raw -= {8:4,9:1}.get(h,0)
            for beta in rates:
                f['sum',beta] = Y*(1000+2*beta)*(2*b+h)
            for a in range(8,14):
                if h+R>=a:
                    f['fund',a] = Y-t
            lost = 4*h-(8 if k else 10)
            if h<=10:
                lost = min(lost,3*h+h%2)
            lo = max(h,10) if k else h
            hi = (h-1)**2//4+1
            for L in sorted({lo,hi,lost//2}):
                if lo<=L<=hi:
                    f['local',v] = raw-2*L
                    f['angle'] = base-max(2*L,lost)
                    f['supply',v] = t*L
                    f['tri'] = 2*L-3*h
                    yield 'vertex',f.copy()
        elif tag=='Y':
            _,d,p = v
            f['users',d,p] = p*(27-2*d+p)//2-(n-p)
            f['diam',d,p] = -(n-p)
            if d>=10:
                f['needM',d,p] = -max(0,d+p-17)
            if d in (11,12):
                f['full',d,p] = 1
                f['pin',d,p] = -2*(n-p)
                f['clip3',d,p] = 0
                for extra in private(d,p,n,B):
                    yield 'private',extra
            for beta in rates:
                _,low = fee(d,p,n,beta,m)
                f['sum',beta] = Y*2000*d-low
                f['root',d,p,beta] = 1000*U+2*beta*V-low
            yield 'vertex',f
        elif tag=='cost':
            yield 'clip',f
        elif tag=='C':
            _,d,p,K,b,h,R = v
            t = K,b,h,R
            f['diam',d,p] = R+h
            f['local',t] = 2*(d-1)
            if d>=10 and K=='M':
                f['needM',d,p] = 1
            if d in (11,12):
                f['pin',d,p] = R
                f['priv',d,p] = min(14-d,R)
                f['clip3',d,p] = -2*h
                f['zk',d,p] = (13-d)*h
            for beta in rates:
                direct,low = fee(d,p,n,beta,m)
                bill = 2000*(2*b+h)+4*beta*(b+h+R)
                if K=='A':
                    bill += (direct-low)//p
                f['sum',beta] = f['root',d,p,beta] = -bill
            for L in (max(h,10) if K=='A' else h,(h-1)**2//4+1):
                if d in (11,12):
                    f['cnf',d,p] = L-R
                f['supply',t] = -L
                yield 'cross',f.copy()
        else:
            assert tag=='edge'
            _,d,p,u,q = v
            for a,b,x,y in ((d,p,u,q),(u,q,d,p)):
                for label in ['diam','users']:
                    f[label,a,b] = f.get((label,a,b),0)+y
                for beta in rates:
                    key = 'root',a,b,beta
                    f[key] = f.get(key,0)-4000*x-4*beta*y
                    f['sum',beta] = -4000*(d+u)-4*beta*(p+q)
            yield 'edge',f

def rhs(pt,B):
    e,D,x,m,c,T,W = pt
    return dict(A=28,M=m,Y=39-m,e=e+c,D=D,x=x,T=T,u=D-e-c,ext=e+c+T,B=-2*B)
