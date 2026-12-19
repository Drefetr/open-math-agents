"""Joint link triangle counts and private group conflicts at degrees 11 and 12."""
from Tight import sharpen
from Refine import private

def detailed(a,m,j,hit,U,B,WC):
    raw,labels,s,rhs=sharpen(a,m,j,hit,U,B,WC)
    eq=set(labels[:s])
    rows=[]
    n=31+m
    for v,c in raw:
        kind=v[0]
        if c.get(('flow',v),0)<0:
            rows.append((v,c))
            continue
        if kind=='full':continue
        if kind in ('A','I','M'):
            _,b,h,R=v
            t=b-R
            base=3*h+h%2 if kind=='A' else 4*h-10
            low=max(10,h) if kind=='A' else h
            high=(h-1)**2//4+1
            for L in sorted({low,high,base//2}):
                if not low<=L<=high:continue
                d=dict(c)
                d['angle']=c.get('rank',0)+3*h-max(base,2*L)
                d['cap2']=c.get('cap',0)+3*h-max(base,2*L)
                d['rankcost']=2*L-3*h
                d['linksum',v]=L*t
                d['local',*v]-=2*(L-low)
                eq.add(('linksum',v))
                rows.append(((*v,L),d))
            continue
        if kind=='Y':
            _,b,p=v
            c['cap2']=c.get('cap',0)
            if b in (11,12):
                c['inc']=c.get('rank',0)
                c['full',b,p]=1
                eq.add(('full',b,p))
                c['pin',b,p]=-2*(n-p)
                c['clip3',b,p]=0
                for l,q,C,z,k,kz in private(b,p,m):
                    if z>p*(27-2*b+p)//2:continue
                    d={('full',b,p):-1,('cnf',b,p):B-C,('pin',b,p):l,('clip3',b,p):2*l,
                       ('priv',b,p):-q,('zk',b,p):B-kz-(z if b==12 else 2*z),'inc':z}
                    if b==12 and z==3:
                        d['inc']=0
                        d['lose',b,p]=-2*k
                        d['z3',b,p]=24-5*k
                        for i in range(4,k+1):
                            d['zero',i]=-3
                            d['zeroH',i]=-(2*k-3)
                    rows.append((('full',b,p,l,q,C,z,k,kz),d))
        if kind=='C':
            _,b,p,K,u,h,R=v
            if b in (11,12):
                c['pin',b,p]=R
                c['priv',b,p]=min(R,14-b)
                c['clip3',b,p]=-2*h
                c['cnf',b,p]=-R
                c['zk',b,p]=h if b==12 else 2*h
            typ=(K,u,h,R)
            low=max(10,h) if K=='A' else h
            for L in (low,(h-1)**2//4+1):
                d=dict(c)
                d['linksum',typ]=-L
                if b in (11,12):d['cnf',b,p]+=L
                rows.append(((*v,L),d))
            continue
        rows.append((v,c))
    labels=sorted(eq,key=str)+sorted(set(rhs).union(*(set(d) for _,d in rows))-eq-{'width'},key=str)
    return rows,labels,len(eq),rhs
