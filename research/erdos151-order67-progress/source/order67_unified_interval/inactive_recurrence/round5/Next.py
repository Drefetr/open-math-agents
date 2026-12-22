"""Second endpoint. Use only the common host relaxation here."""
from Verify import *

@cache
def read35():
    domain()
    with gzip.open(masks,'rt') as f:
        ans={tuple(map(int,r[:6])):int(r[7]) for r in list(csv.reader(f))[1:] if r[0]=='35' and int(r[7])}
    assert len(ans)==2181 and min((v&-v).bit_length()-1 for v in ans.values())==77
    return ans

@cache
def slice35(g):
    r,m,j=g
    c=cut(r,m)
    result=[]
    for k,v in read35().items():
        H,a,E,D,e,q=k
        if a!=32-r or (1 if a==25 or E<24 else 2)!=j or D-e<c:continue
        V=v%(2<<(4*(35-m)))
        if V:
            result.append((k,V,e+c,e+mark(r+m,r,D-e)))
    return result

def scopes():
    for m in range(16):
        for r in range(8):
            for j in (1,2):
                g=(r,m,j)
                if slice35(g):yield g

def base35(g):
    records=slice35(g)
    pars=dict(e=min(q[2] for q in records),ext=min(q[3] for q in records),
              x=min((v&-v).bit_length()-1 for k,v,*_ in records),rank=0,
              D=min(k[3] for k,*_ in records))
    return pars

def search35(g):
    from Discover import price
    U,B=1486,140
    ps=[]
    for i in range(15):
        sys=system(g,U,B,base35(g),35)
        p,w=price(sys)
        if w<U:
            ps.append(('width',p))
            U=w//2*2
            if U<0:break
        else:
            for target in ('e','ext','x','D'):
                if target not in sys[2]:continue
                # Maximise the lower-bound expression.
                for v,d in sys[0]:d['width']=d.get(target,0)
                p,w=price(sys)
                ps.append((target,p))
            break
    print(g,U,len(ps),flush=True)
    return g,ps

if __name__=='__main__':
    from multiprocessing import Pool
    G=list(scopes())
    with Pool(5) as pool:
        result=pool.map(search35,G,chunksize=1)
    (HERE/'Next.json.gz').write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
