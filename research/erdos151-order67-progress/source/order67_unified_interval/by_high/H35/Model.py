"""Simultaneous contact inequalities at H=35 and for the H=34 all-active replay."""
import csv,gzip,sys,hashlib
from pathlib import Path
from functools import cache
from fractions import Fraction
from Eleven import bounds
from collections import defaultdict
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BASE=ROOT/'integration/round5/update'
sys.path.insert(0,str(ROOT/'inactive_recurrence/round5'))
from System import table, F12, floor
from Refine import private
sys.path.append(str(ROOT/'simultaneous_selection/round5'))
from Residual import lines

def inputs():
    def read(path,digest):
        assert hashlib.sha256(path.read_bytes()).hexdigest()==digest
        with gzip.open(path,'rt') as f:
            return [tuple(map(int,row)) for row in list(csv.reader(f))[1:] if row[0]=='35']
    records=read(BASE/'Reduced.csv.gz','df54c968536dc98592eec3a3e322b7729f6e5c2a2717b941deb5af6da5f6f837')
    direct=ROOT/'critical_transfer/round17/After.csv.gz'
    if direct.exists():
        assert read(direct,'306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6')==records
    src={r[:6]:r[6] for r in records}
    cases=[]
    masks=defaultdict(int)
    for t in read(BASE/'Refinements.csv.gz','95f3f4838dc95d166045a5f8797084229f544a46b814b50033f7b763eacfa654'):
        if t[9]<0:continue
        v=t[-1]&src.get(t[:6],0)
        if not v:continue
        masks[t[:6]]|=v
        while v:
            x=(v&-v).bit_length()-1
            cases.append((*t[:18],x))
            v-=1<<x
    assert len(records)==579 and src==masks and len(cases)==6167
    return records,cases

def bound(t):
    H,a,E,D,e,j,c,u,m,S,f,g,h,ai,am,ii,im,mm,x=t
    T=5*f+6*g+7*h
    r=67-H-a
    WC=18*a-D-u+18*r-abs(S-8*r)+26*m-T
    W=WC+18*(H-m)+2*x
    assert W%2==0 and c+u+e==D
    # W = 4 times the bare edge count plus the marked degree sum.
    W-=(W-8*a-e-c-S-T)%4
    return dict(e=e+c,u=u,x=x,S=S,T=T,D=D,W=W,WC=WC,ext=e+c+S+T)

def hit(a,E):
    # Number of independent active omissions that is impossible. The
    # older order-25 and excess-16 floors already suffice for these caps.
    q={(30,24):1,(31,26):1,(31,34):3,(32,26):1,
       (32,30):2,(32,34):2,(32,38):3,(32,40):4,(32,48):5,(33,22):1}[a,E]
    for s in range(q,a-24):
        emax=min(s*s//3, q*(s-q)+(s-q)**2//3)
        assert 8*s-2*emax+(20 if 29<=a-s<=31 else 16)>E
    return q

def system(a,m,E,U,V,B,H=35):
    assert H==35 or (H==34 and a==33 and m in (0,1) and E==22)
    r=67-H-a
    n=67-H+m
    hit_num=hit(a,E)
    rows,eq=table(m,r,U,B,H)
    extra=[]
    def put(v,c):
        extra.append((v,{k:w for k,w in c.items() if w}))
    for v,c in rows:
        kind=v[0]
        if kind=='full':continue
        c.pop('strict',None)
        if hit_num>1:c.pop('phi',None)
        if kind in ('A','I','M'):
            _,b,h,R=v
            t=b-R
            # lower bound on lost ordered paths in a full marked link
            base=(3*h+h%2 if kind=='A' else min(3*h,4*h-10))
            low=max(10,h) if kind=='A' else h
            # Local upper bound at a positive start, including mixed positions
            lim=(17*h+8*R+24*t+6*m-floor(b,h,8 if kind=='A' else 0))//2
            high=min(lim,(h-1)**2//4+1)
            for L in sorted({low,high,base//2,(base+1)//2}):
                if not low<=L<=high:continue
                d=dict(c)
                d['angle']=c.get('rank',0)+3*h-max(base,2*L)
                d['cap2']=c.get('cap',0)+3*h-max(base,2*L)
                d['rankcost']=2*L-3*h
                d['linksum',v]=L*t
                eq.add(('linksum',v))
                d['inc']=d.get('rank',0)+h*R-h*int(b+h==13)
                d['inc2']=d['inc']+3*h-2*L
                d['local',v]=17*h+8*R+6*m-2*L-floor(b,h,8 if kind=='A' else 0)
                for i in range(6,13):
                    if t<=12-i:d['busy',i]=H-m-t
                put((*v,L),d)
            continue
        if kind=='Y':
            _,b,p=v
            c['cap2']=c.get('cap',0)
            c['inc']=c.get('rank',0)
            if b>=10:c['needM',b,p]=-max(0,b+p-17)
            if b in (11,12):
                c['full',b,p]=1
                eq.add(('full',b,p))
                c['pin',b,p]=-2*(n-p)
                c['clip3',b,p]=0
                for l,j,C,z,k,kz in private(b,p,m):
                    d={('full',b,p):-1,('cnf',b,p):B-C,('pin',b,p):l,('clip3',b,p):2*l,
                       ('priv',b,p):-j,('zk',b,p):B-kz-(z if b==12 else 2*z),
                       'inc':z}
                    if b==12 and z==3:
                        if j>2*(p-max(0,6-p)):continue
                        d['inc']=0
                        d['lose',b,p]=-2*k
                        d['z3',b,p]=24-5*k
                        for i in range(4,k+1):
                            d['zero',i]=-3
                            d['zeroH',i]=-(2*k-3)
                    if b==12:
                        if z and k+z>12:continue
                        for i in range(6,min(12,k+z)+1):
                            d['busy',i]=-z
                    if b==11:
                        opt=bounds(z,p)
                        if opt is None:continue
                        conflicts,debit,degree,single=opt
                        if degree+kz>13*z:continue
                        d['inc']=single
                        d['zk',b,p]=B-kz-debit
                        d['cnf',b,p]+=z*(z-1)//2-z*z//3-conflicts
                    d['inc2']=d['inc']
                    put(('block',b,p,l,j,C,z,k,kz),d)
            elif p:
                c['inc']+={10:17,13:0}.get(b,n-p)
            c['inc2']=c['inc']
            c['diam',b,p]=p-n
        if kind=='cost':c['inc2']=c['inc']=-1
        if kind=='C':
            _,b,p,k,u,h,R=v
            if b in (11,12):
                c['pin',b,p]=R
                c['priv',b,p]=min(R,14-b)
                c['clip3',b,p]=-2*h
                c['cnf',b,p]=-R
                c['zk',b,p]=h-R if b==12 else 2*h-R
            c['diam',b,p]=h+R
            tag=(k,u,h,R)
            low=max(10,h) if k=='A' else h
            lim=(17*h+8*R+24*(u-R)+6*m-floor(u,h,8 if k=='A' else 0))//2
            high=min(lim,(h-1)**2//4+1)
            if high<low:continue
            for L in sorted({low,high}):
                d=dict(c)
                d['linksum',tag]=-L
                d['local',tag]=2*(b-1)
                if b>=10 and k=='M':d['needM',b,p]=1
                if b in (11,12):d['cnf',b,p]+=L
                put((*v,L),d)
            continue
        if kind=='edge':
            _,b,p,u,q=v
            for key in ('diam',):
                c[key,b,p]=q
                c[key,u,q]=c.get((key,u,q),0)+p
        put(v,c)
    for v,c in extra:
        kind=v[0]
        if kind not in ('Y','C','edge'):continue
        for key in list(c):
            if type(key)!=tuple or key[0]!='sh':continue
            _,b,p=key
            N=66-b
            K=n-p
            if hit_num>1:
                if kind=='Y':
                    if p>=r+m+hit_num:c[key]=U-4*F12[N-41]
                    elif E<=42 or p>r+m:c[key]=U-4*F12[N-42]-18
                    else:c[key]=U-4*F12[N-43]-38
                if kind=='C':c[key]=-2*(2*v[4]+v[5])
            if p>=r+m+hit_num:
                if kind=='Y':bc=V
                if kind=='C':bc=-2*(v[4]+v[5]+v[6])
                if kind=='edge':
                    bc=-2*(v[4]*int((b,p)==v[1:3])+v[2]*int((b,p)==v[3:5]))
                for idx,(u,l,w,z) in enumerate(choices(b,K)):
                    c['res',b,p,idx]=w*c[key]+(u-w)*bc + (4*w*F12[N-41]-2*K*l-2*(N-K)*z if kind=='Y' else 0)
    for v,c in extra:
        Y=H-m
        c['combined']=Y*c.get('width',0)+sum(w for k,w in c.items() if type(k)==tuple and k[0]=='sh')-U*(v[0]=='Y')
        c['conflicts']=-Y*c.get('B',0)+2*sum(w for k,w in c.items() if type(k)==tuple and k[0]=='cnf')-2*B*(v[0]=='block')
    if hit_num==1:
        for v,c in extra:
            for rate in (0,15,25):
                c["cprice",rate]=cprice(v,n,a,rate)
    eq.update(('x','D','e','u','T','S'))
    rhs=dict(A=a,I=r,M=m,Y=H-m,upper=-U,B=-2*B)
    labels=sorted(eq,key=str)+sorted(set(rhs).union(*(set(c) for v,c in extra))-eq-{'width'},key=str)
    return extra,rhs,labels,len(eq)

@cache
def choices(b,K):
    N=66-b
    opts=[(u,l,w,z)for u,l in lines(N)for w,z in lines(N)if u>w]
    return sorted(set(max(opts,key=lambda t:Fraction(2*K*t[1]+2*(N-K)*t[3]-(t[0]-t[2])*bc,t[2])) for bc in range(12*K,17*K,8)))

@cache
def cvertex(n,b,h,R,rate):
    # one comparison at a C root of degree d, t pure neighbours
    t=b-R
    return min(cpoint(n,d,t,rate)+cpoint(n,2*b+h-d,t,rate) for d in range(b,b+h+1))

@cache
def cpoint(n,d,t,rate):
    p=d-t
    N=65-d
    k=n-2-p
    F=F12[N-41]
    charge=0
    if rate:
        charge=max(2*rate*(k*l+(N-k)*z-2*w*F)//(u-w)
                    for u,l in lines(N) for w,z in lines(N) if (u-w)*100>=w*rate)
    return 200*(p*d+F)+charge+2*rate*(p*(p+d)-(n-1)*d)

def cprice(v,n,a,rate):
    if v[0]=='Y':
        _,b,p=v
        def g(d,k):return 400*d*k+4*rate*k*k
        # looser if neighbours outside A
        return 200*b*a*(n-1)-(a-p)*g(b,p)-p*g(b-1,p-1)
    if v[0] not in ('A','M','I'):return 0
    kind,b,h,R,L=v
    active=kind=='A'
    # maximum favourable benefit from marked and bare hits, relaxing non-active occurrences
    width=2*b+h
    val=cvertex(n,b,h,R,rate)
    no=a-active
    price=(n-1)*(a-2*active)*width*100-no*val
    price+=h*((val-cvertex(n,b,h-1,R,rate)) if n==a else max(0,val-cvertex(n,b,h-1,R,rate)))
    if R:price+=R*((val-cvertex(n,b-1,h,R-1,rate)) if n==a else max(0,val-cvertex(n,b-1,h,R-1,rate)))
    return price
