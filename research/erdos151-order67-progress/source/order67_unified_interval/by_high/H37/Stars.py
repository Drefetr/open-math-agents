"""Joint test for the entire family of closed pure neighbourhoods."""
from Contact import model, knobs, here, checked
from Path import due
from System import floor
from functools import cache
import gzip, json


@cache
def options(b,p,n):
    # z zeros, i singletons at pure anchors, j at positive anchors
    cap={11:8,12:3}[b]
    t=b-p
    result={}
    for z in range(cap+1):
        if b==12 and z==3 and p<3:continue
        if z and not p:continue
        for i in range((14-b)*t+1):
            for j in range((14-b)*p+1):
                if z+i+j>n-p:continue
                k=max(i-t,0)+max(j-p,0)
                l=2*z+i+j
                if b==12:
                    C=(z+k)*(z+k-1)//2
                    c=z*k
                    if z and (k+z+1>13 or z==3 and k>9): continue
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



def closure_rows(c,v,m):
    """Common Q-degree bounds, actual link closures and simultaneous omissions."""
    kind=v[0]
    c['omit']=15*c.get('joint',0)
    c['inc2']=c.get('inc',0)
    if kind in ('A','M'):
        _,b,h,R=v
        k=8 if kind=='A' else 0
        L=(c['tri']+3*h)//2
        f=8*R+6*min(m,R)+17*h+3*min(m,h-k)-2*L-floor(b,h,k)
        if k:f-={8:4,9:1}.get(h,0)
        c['local',kind,b,h,R]=f
        c['inc2']-=c['tri']
        c['omit']+=(37-m)*c['tri']-(6*(b-R)*(L-h) if k else 0)
    elif kind=='C':
        _,d,p,K,b,h,R=v
        c['local',K,b,h,R]=2*(d-1)


def build(r,m,g,B,U=None,t11=False,tight=None,closure=False):
    if t11:import T11
    rows,rhs,L,s=model(r,m)
    eq=set(L[:s])|set(knobs[:-1])
    n=30+m
    Y=37-m
    cols=[]
    for v,c in rows:
        kind=v[0]
        if kind=='full':continue
        if tight is not None:
            fixedS,fixedT,V=tight
            typ=kind if kind!='C' else v[3]
            if typ in ('I','M'):
                h=v[-2]
                if typ=='I' and r==1 and h!=fixedS:continue
                if typ=='M' and m==1 and h!=fixedT:continue
        if t11:T11.add(c,v,r,m,g,n,Y)
        if tight is not None and kind in ('Y','C','edge'):
            for x,y in [(50,38),(48,40),(47,40),(52,38)]:
                key=('res',x,y)
                if kind=='Y':
                    _,d,p=v
                    c['split',x,y,d,p]=c[key]-Y*y*2*d+y*U+(x-y)*V
                if kind=='C':
                    _,d,p,*_=v
                    c['split',x,y,d,p]=c[key]
                if kind=='edge':
                    _,d,p,u,q=v
                    for b1,b2,b3,b4 in ((d,p,u,q),(u,q,d,p)):
                        ekey=('split',x,y,b1,b2)
                        c[ekey]=c.get(ekey,0)-4*y*b3-2*(x-y)*b4
        width=c.pop('width',0)
        if width:
            c['joint']=Y*width
        if U is not None:
            if g==1:
                from deletion_rows import phi
                w=phi(1)
                if kind in ('A','I','M'):
                    _,b,h,R=v
                    c['phi']=-(30-r-int(kind=='A'))*w[width]
                    if kind=='A':
                        c['phi']-=8*(w[width-1]-w[width])+100*R
                elif kind=='Y':
                    c['phi']=-(30-r)*w[width]
                elif kind=='C' and v[3]=='A':
                    d=v[1]
                    c['phi']=w[2*d]-w[2*d-2]
            if kind=='edge':
                _,d,p,u,q=v
                for a1,a2,a3 in [(d,p,u),(u,q,d)]:
                    c['sh',a1,a2]=c.get(('sh',a1,a2),0)-4*a3
            if kind=='Y':
                _,d,p=v
                c['sh',d,p]=U-due(g,d,p)
        if kind in ('A','I','M'):
            _,b,h,R=v
            c['bare']=-R
            t=b-R
            for d0 in range(8,14):
                if h+R>=d0:c['fund',d0]=Y-t
            low=max(h,10) if kind=='A' else h
            high=(h-1)**2//4+1
            loss=c.get('rank',0)+3*h-c.get('angle',0)
            eq.add(('supply',v))
            for l in sorted({low,high,loss//2}):
                if low<=l<=high:
                    f=c.copy()
                    f['supply',v]=t*l
                    f['angle']=c.get('rank',0)+3*h-max(loss,2*l)
                    f['cap2']=c.get('cap',0)+3*h-max(loss,2*l)
                    f['tri']=2*l-3*h
                    if closure:closure_rows(f,v,m)
                    cols.append(f)
            continue
        if kind=='Y':
            _,d,p=v
            c['joint']-=due(g,d,p)
            c['zeroP',d,p]=min(c.get(('zeroP',d,p),0),(14-d)*p)
            if d in (11,12):
                eq.add(('full',d,p))
                c['full',d,p]=1
                c['pin',d,p]=-2*(n-p)
                c['clip3',d,p]=0
                c['zeroP',d,p]=0
                for l,j,C,z,k,K in options(d,p,n):
                    f={('full',d,p):-1, ('pin',d,p):l,('clip3',d,p):2*l,
                       ('priv',d,p):-j,('cnf',d,p):B-C,
                       ('zk',d,p):B-K-z*(13-d),('zeroP',d,p):min(z,(14-d)*p)}
                    if d==12:
                        if z:
                            for d0 in range(8,min(13,k+z+1)+1):
                                f['fund',d0]=-z
                        if z==3:
                            f['zeroP',d,p]=0
                            f['z3',d,p]=24-5*k
                            f['lose',d,p]=-2*k
                            for i in range(4,k+1):
                                f['zero',i]=-3
                                f['zeroH',i]=-(2*k-3)
                    cols.append(f)
        if kind=='C':
            _,d,p,k,b,h,R=v
            penalty=max(((due(g,d,p)-due(g,d,p-j)+j-1)//j
                         for j in range(1,min(r+m,p)+1)),default=0)
            c['joint']=-2*(2*b+h)+(penalty if k!='A' else 0)
            if U is not None:
                c['sh',d,p]=c['joint']
            if d in (11,12):
                c['pin',d,p]=R
                c['priv',d,p]=min(14-d,R)
                c['clip3',d,p]=-2*h
                c['zk',d,p]=(13-d)*h
            for l in (max(10,h) if k=='A' else h,(h-1)**2//4+1):
                f=c.copy()
                if d in (11,12):f['cnf',d,p]=l-R
                f['supply',(k,b,h,R)]=-l
                if closure:closure_rows(f,v,m)
                cols.append(f)
            continue
        if kind=='edge':
            _,d,p,u,q=v
            c['joint']=-4*(u+d)
        if closure:closure_rows(c,v,m)
        cols.append(c)
    rhs['bare']=-2*B
    labels=sorted(eq,key=str)+sorted((set(rhs)|set().union(*(set(c) for c in cols)))-eq,key=str)
    return cols,labels,len(eq),rhs


def prices(filename='Stars.json.gz'):
    data = json.loads(gzip.decompress((here/filename).read_bytes()))
    out = {}
    for group,vectors in data:
        r,m,g,B,*cap = group
        assert 0<=r<=2 and 1<=g<=4 and B>=0 and len(cap) in (0,1,4)
        if not vectors: continue
        if len(cap)==4:
            assert g==1
            closure=filename=='Omit.json.gz'
            if closure:assert r==0 and m<=2
            sys=build(*group[:5],t11=True,tight=cap[1:],closure=closure)
        else:
            sys=build(*group,t11=filename=='T11.json.gz')
        assert tuple(group) not in out
        out[tuple(group)] = [checked(sys,v) for v in vectors]
    return out


def passmask(key,c,m,S,T,mask,lines,audit=False):
    from Path import hit
    H,a,E,D,e,j=key
    if a==27:
        return mask
    r=30-a
    required=hit(a,E)
    cap=({28:46,29:50,30:56}[a]-e)//2+5*r+8*m
    u=D-e-c
    w0=1206-D-u-abs(S-8*r)+8*m-T

    for (s,l,g,B,*limit),vs in lines.items():
        if (s,l)!=(r,m) or g<required or B<cap:continue
        if len(limit)==4:
            L,s0,t0,V=limit
            if S!=s0 or T!=t0 or w0-666+18*m>V:continue
            limit=[L]
        if audit:
            # Independent direct evaluation of each remaining bit.
            for x in range(81,mask.bit_length()):
                if not mask>>x&1 or limit and w0+2*x-((w0+2*x-e-c-S-T)%4)>limit[0]:continue
                pt=(1,e+c,D,x,S,T,u,e+c+S+T,e)
                if any(sum(i*j for i,j in zip(pt,row,strict=True))<0 for row in vs):
                    mask ^= 1<<x
            continue
        exempt=0
        if limit:
            nextW=limit[0]+4-((limit[0]-e-c-S-T)%4)
            exempt=mask & (-1 << max(0,(nextW-w0+1)//2))
        for w,A,L,F,G,J,P,N,O in vs:
            v=w+A*(e+c)+L*D+G*S+J*T+P*u+N*(e+c+S+T)+O*e
            if F<0:
                mask &= (1<<(v//(-F)+1))-1 if v>=0 else 0
            elif F>0:
                mask &= -1 << max(0,-(v//F))
            elif v<0:
                mask=0
            if not mask:break
        mask |= exempt
        if not mask:return 0
    return mask
