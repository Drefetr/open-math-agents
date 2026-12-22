from Refine import *

def last(key,X,U,B,K):
    e,c,d=key
    assert c==0
    m,_,base=config(key,X)
    rows,rhs,labels,s=setup(0,U,B,base)
    r=[]
    extra=2000 if e>18 else 0
    cap=(1524*e-760*33+extra-(513 if K==7 else 1026 if K>=8 else 0))//312
    if e==20:cap=min(cap,17)
    if (X-d+e)%2==0:
        rhs['upper']=max(rhs['upper'],-(1206-2*d+e+2*X-2))
    rhs['surplus']=-6*cap
    for v,f in rows:
        if v[0]=='A':f['surplus']=-f.get('rankcost',0)
        if v[0]=='Y':
            _,b,p=v
            f['gain',b,p]=5*f.get(('sh',b,p),0)+2*cap
        if v[0]=='C':
            _,b,p,_,u,h,R,L=v
            f['gain',b,p]=5*f.get(('sh',b,p),0)-2*(L-h)
        if v[0]=='edge':
            for i,val in list(f.items()):
                if isinstance(i,tuple) and i[0]=='sh':
                    f['gain',i[1],i[2]]=5*val
    for v,f in rows:
        if v[0]=='A':
            _,b,h,R,L=v
            if e==18 and h>=13:continue
            f['slack']=f.get('strict',0)-52*f.get('rankcost',0)
            if K>=7 and b-R<=9-K:
                for i in range(7,12):f['tr',i]=max(0,h-i)
                f['positions']=1
                f['large']=int(h>=10)
        if v[0]=='block' and v[1]==12 and v[6]==3 and v[7]>K:continue
        r.append((v,f))
    if K>=7:
        for i in range(7,12):rhs['tr',i]=max(0,2*K+15-3*i)
        rhs['positions']=3
        rhs['large']=1 if K==7 or e>18 else 2
    rhs['slack']=760*33-1524*e-(2000 if e>18 else 0)
    return r,rhs,labels+sorted((set(rhs)|set().union(*(set(c) for _,c in r)))-set(labels)-{'width'},key=str),s


def start(key,X):
    _,U,_=config(key,X)
    if (X-key[2]+key[0])%2==0:U-=2
    return U,27

def task(job):
    from Discover import price
    key,X,K=job
    U,B=start(key,X)
    P=[]
    for i in range(20):
        sys=last(key,X,U,B,K)
        p,t=price(sys)
        if t<U:
            U=t//2*2
            P.append(('width',p))
            if U<0:break
        else:
            p,t=price(sys,'B')
            if t>=2*B:break
            B=t//2
            P.append(('B',p))
            if B<0:break
    print(key,X,K,U,B,int(U>=0 and B>=0),flush=True)
    return key,X,K,P

if __name__=='__main__':
    from multiprocessing import Pool
    rows=json.loads(gzip.decompress((HERE/'Fixed.json.gz').read_bytes()))
    jobs=[(tuple(k),x,K) for k,x,Q in rows if not Q for K in (6,7,8,9)]
    with Pool(6) as pool:
        data=pool.map(task,jobs,chunksize=1)
    (HERE/'Last.json.gz').write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
