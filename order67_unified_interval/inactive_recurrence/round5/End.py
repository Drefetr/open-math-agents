from Last import *

def layer(key,X,K,B,gap,split=0,low=None):
    U,_=start(key,X)
    rows,rhs,L,s=last(key,X,U-gap,B,K)
    out=[]
    if key[0]==20:rhs['slack']=-6619
    if split>0:rhs['spread']=split
    if split<0:rhs['spread']=split+1
    if low is not None:rhs['blow']=2*low
    for v,f in rows:
        if v[0]=='A':
            _,b,h,R,l=v
            if split:f['spread']=max(0,h+R-9)*(1 if split>0 else -1)
            if low is not None:f['blow']=R
        if v[0]=='block' and v[1]==11 and split<0:
            _,b,p,l,j,C,z,k,c=v
            if z*max(0,z-4)+c+z>9*z-split-1:continue
        if v[0]=='Y':
            _,b,p=v
            f['diam',b,p]=p-33
            if b<9 and not gap:f['noshort']=-1
        elif v[0]=='C':
            _,b,p,k,u,h,R,l=v
            f['diam',b,p]=h+R
        elif v[0]=='edge':
            _,b,p,u,q=v
            f['diam',b,p]=q
            f['diam',u,q]=f.get(('diam',u,q),0)+p
        out.append((v,f))
    z=set().union(*(set(c) for _,c in out))-set(L)-{'width'}
    L=L+sorted(z|set(rhs)-set(L),key=str)
    if low is None:L.insert(s,L.pop(L.index('B')))
    return out,rhs,L,s+int(low is None)


def system_end(k,x,K,lo,hi,gap,split):
    sys=layer(k,x,K,hi,gap,split,lo)
    for _,c in sys[0]:c['width']=c.get('angle',0)
    return sys

def search(job):
    from Discover import price
    k,x,K,lo,hi,gap,split=job
    p,w=price(system_end(*job))
    if w<0:
        print(job,w,flush=True)
        return [(job,p)]
    if lo<hi:
        pivot=(lo+hi)//2
        return search((k,x,K,lo,pivot,gap,split))+search((k,x,K,pivot+1,hi,gap,split))
    if not split:
        return search((*job[:-1],-11))+search((*job[:-1],11))
    print('OPEN',job,w,flush=True)
    return [(job,[])]

if __name__=='__main__':
    from multiprocessing import Pool
    jobs=[]
    from Replay import last,data
    for rec in data('Last'):
        (key,x,K),(U,b)=last(rec)
        if min(U,b)>=0:
            for gap in (0,4):
                for lo,hi in [(0,8),(9,10),(11,b)]:
                    if lo<=hi:jobs.append((key,x,K,lo,hi,gap,0))
    with Pool(5) as pool:
        data=pool.map(search,jobs,chunksize=1)
    (HERE/'End.json.gz').write_bytes(gzip.compress(json.dumps(sum(data,[]),separators=(',',':')).encode(),mtime=0))
