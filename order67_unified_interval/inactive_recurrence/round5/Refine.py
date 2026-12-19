"""Private-group options for H34 and H35.

The matrix below private() uses h*R. Path33End checks a zero inc weight.
The published Fixed, Last and End vectors predate that correction.
Use Replay.py for the exclusion.
"""
from functools import cache
from Verify import *

@cache
def private(b,p,m):
    # z zeros, i singletons at pure anchors, j at positive anchors
    cap={11:8,12:3}[b]
    t=b-p
    result={}
    for z in range(cap+1):
        if b==12 and z==3 and p<3:continue
        if z and not p:continue
        for i in range((14-b)*t+1):
            for j in range((14-b)*p+1):
                if z+i+j>33+m-p:continue
                k=max(i-t,0)+max(j-p,0)
                l=2*z+i+j
                if b==12:
                    C=(z+k)*(z+k-1)//2
                    c=z*k
                    if z==3 and k>9:continue
                else:
                    c=max(z-3,0)*k
                    C=z*(z-1)//2-z*z//3+c
                    C+=(max(i-2*t,0)+max(j-2*p,0))*max(0,(k+1)//2-1)
                data=(l,j,C,z,k,c)
                if (z,k) not in result:result[z,k]=[]
                result[z,k].append(data)
    forkey=[]
    for vals in result.values():
        for l,j,C,z,k,c in sorted(vals,reverse=True):
            if any(h>=l and g<=j and a<=C and q==z and w<=k for h,g,a,q,w,v in forkey):continue
            forkey.append((l,j,C,z,k,c))
    return forkey

def model(m,U,B):
    rows,eq=table(m,0,U,B)
    extra=[]
    def put(v,c):
        extra.append((v,{k:w for k,w in c.items() if w}))
    for v,c in rows:
        kind=v[0]
        if kind=='full':continue
        if kind in ('A','M'):
            _,b,h,R=v
            t=b-R
            # lower bound on lost ordered paths in a full marked link
            base=(3*h+h%2 if kind=='A' else 2*(2*h-5))
            low=max(10,h) if kind=='A' else h
            high=(h-1)**2//4+1
            for L in sorted({low,high,base//2}):
                if not low<=L<=high:continue
                d=dict(c)
                d['angle']=c.get('rank',0)+3*h-max(base,2*L)
                d['cap2']=c.get('cap',0)+3*h-max(base,2*L)
                d['rankcost']=2*L-3*h
                d['omit']=(34-m)*(2*L-3*h)
                d['linksum',v]=L*t
                eq.add(('linksum',v))
                d['inc']=d.get('rank',0)+h*R-h*int(b+h==13)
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
                c['pin',b,p]=-2*(33+m-p)
                c['clip3',b,p]=0
                for l,j,C,z,k,kz in private(b,p,m):
                    d={('full',b,p):-1,('cnf',b,p):B-C,('pin',b,p):l,('clip3',b,p):2*l,
                       ('priv',b,p):-j,('zk',b,p):B-kz-(z if b==12 else 2*z),
                       'inc':z}
                    if b==12 and z==3:
                        d['inc']=0
                        d['lose',b,p]=-2*k
                        d['z3',b,p]=24-5*k
                        for i in range(4,k+1):
                            d['zero',i]=-3
                            d['zeroH',i]=-(2*k-3)
                    put(('block',b,p,l,j,C,z,k,kz),d)
            elif p:
                c['inc']+={10:17,13:0}.get(b,33+m-p)
        if kind=='cost':c['inc']=-1
        if kind=='C':
            _,b,p,k,u,h,R=v
            if b in (11,12):
                c['pin',b,p]=R
                c['priv',b,p]=min(R,14-b)
                c['clip3',b,p]=-2*h
                c['cnf',b,p]=-R
                c['zk',b,p]=h if b==12 else 2*h
            a=(k,u,h,R)
            low=max(10,h) if k=='A' else h
            for L in (low,(h-1)**2//4+1):
                d=dict(c)
                d['linksum',a]=-L
                d['omit']=-6*(L-h)
                if b>=10 and k=='M':d['needM',b,p]=1
                if b in (11,12):d['cnf',b,p]+=L
                put((*v,L),d)
            continue
        put(v,c)
    for _,col in extra:
        col['omit']=col.get('omit',0)+15*sum(v for k,v in col.items() if type(k)==tuple and k[0]=='sh')
    return extra,eq

def setup(m,U,B,base):
    rows,eq=model(m,U,B)
    rhs=dict(base,A=33,I=0,M=m,Y=34-m,upper=-U,B=-2*B,rank=6)
    eq.update(('x','D','e','u','T'))
    rhs['rankcost']=6
    eq.intersection_update(set(rhs).union(*(set(d) for _,d in rows)))
    labels=sorted(eq,key=str)+sorted(set(rhs).union(*(set(c) for v,c in rows))-eq-{'width'},key=str)
    return rows,rhs,labels,len(eq)

def config(key,X):
    e,c,d=key
    m=int(c>0)
    U=(1206-2*d+e+c+8*m-c+2*X)//2*2
    return m,U,dict(e=e+c,D=d,u=d-e-c,T=c,x=X,strict=25392-1524*(e+c))

def find(job):
    from Discover import price
    key,X=job
    m,U,base=config(key,X)
    B=25 if m else 27
    proof=[]
    for j in range(22):
        sys=setup(m,U,B,base)
        p,w=price(sys)
        if w<U:
            proof.append(('width',p))
            U=w//2*2
            if U<0:break
        else:
            p,t=price(sys,'B')
            if t>=2*B:break
            proof.append(('B',p))
            B=t//2
            if B<0:break
    ok=U>=0 and B>=0
    print(key,X,U,B,len(proof),int(ok),flush=True)
    return key,X,proof if not ok else []

if __name__=='__main__':
    from multiprocessing import Pool
    rows=json.loads(gzip.decompress((HERE/'Trial.json.gz').read_bytes()))
    jobs=[(tuple(k),x) for k,_,mask in rows for x in range(83,100) if mask>>x&1]
    with Pool(5) as pool:
        data=pool.map(find,jobs,chunksize=1)
    (HERE/'Fixed.json.gz').write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
