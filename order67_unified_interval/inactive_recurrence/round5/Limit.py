from Verify import *

def limits(m):
    g=0,m,1
    return g,dict(params(g),e=24,D=24)

def discover(m):
    from Discover import price
    g,base=limits(m)
    U,B=(1378,25) if m else (1386,27)
    prices=[]
    while U>=0:
        p,t=price(system(g,U,B,base))
        assert t<U
        prices.append(p)
        U=t//2*2
    return prices

if __name__=='__main__':
    result=[discover(m) for m in range(2)]
    print('Steps',*map(len,result))
    (HERE/'Limit.json.gz').write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
