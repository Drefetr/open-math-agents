"""Apply the two omission certificates before enabling any common deletions."""
from pathlib import Path
import csv, gzip, json, sys
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'active28'))
from Check import read, bits, counts, extremes, freeze, HEADER
from Matrix import price, TOTALS
from Audit import audit
from Placement import profiles
from Peeling import floor, dense_cap

if not __debug__:
    raise RuntimeError('Enable assertions')

def certificate(m,U,entries,common):
    w = {freeze(k):v for k,v in entries}
    assert len(w)==len(entries) and 0<=m<=8 and type(U)==int
    # All 29 lows are active. No phi term of the 28-active model can be used.
    assert not w.get('phi')
    if not common:
        assert not w.get('joint') and not any(v for k,v in w.items() if k[0]=='sh')
    worst,n = price(m,U,w)
    assert audit(m,U,w)==worst
    p = defaultdict(int,w)
    origin = 29*p['A']+m*p['M']+(38-m)*p['Y']-20000*worst
    def test(t):
        ec,D,x,S,T,u,ext = t
        direct = origin+sum(p[k]*v for k,v in zip(TOTALS,t,strict=True))
        alt = 29*p['A']+38*p['Y']+m*(p['M']-p['Y'])-20000*worst
        alt += ec*(p['e']-p['u']+p['ext']) + D*(p['D']+p['u']) + x*p['x'] + T*(p['T']+p['ext'])
        assert alt==direct and S==0
        return direct
    return test,[m,U,n,worst]

@cache
def mixed(m,c):
    first = {t for s,t,*_ in profiles(0,m,c)}
    second = set()
    for z in range(dense_cap(m,c)+1):
        t = c+2*z
        if 5*m<=t<=7*m and c+t>=max(10*m,floor(m,0,c)) and 2*t>=floor(m,0,t):
            second.add(t)
    assert first==second
    return sorted(first)

@cache
def choices(e,D,x):
    assert x>=83
    pts = []
    for m in range(39-(x+3)//4):
        for c in range(D-e+1):
            for T in mixed(m,c):
                u = D-e-c
                ext = e+c+T
                W = 1206-D-u+8*m-T+2*x
                W -= (W-ext)%4
                assert W==4*((377-u+13*m+9*(38-m)+x)//2)-232-ext
                pts.append((m,W,(e+c,D,x,0,T,u,ext)))
    return pts

def rows(data):
    for k,v in data.items():
        for x in bits(v):
            yield k,x

def cut(data):
    omit = json.loads(gzip.decompress((here/'Omit.json.gz').read_bytes()))
    assert len(omit)==2
    pts = defaultdict(set)
    left = []
    removed = defaultdict(int)
    trace = []
    for k,x in rows(data):
        H,a,E,D,e,j = k
        assert H==38 and a==29 and j in (1,2) and E%2==e%2==0 and 22<=E<=e
        U = 116+E//2
        if U>=135:
            assert e>=38 and D<=43
            for m,W,t in choices(e,D,x):
                assert m in (0,1)
                pts[m].add(t)
            tag = 'OMIT'
        elif j==2:
            assert U in (133,134)
            tag = 'LAST126' if U<134 else 'LAST127'
        elif U==127:
            tag = 'SPAN128'
        else:
            assert 128<=U<=134 and e>=24
            left.append((k,x))
            continue
        removed[k,tag] |= 1<<x
    for m,entries in enumerate(omit):
        evaluate,meta = certificate(m,1500,entries,False)
        upper = max(map(evaluate,pts[m]))
        assert upper<0
        trace.append(['OMIT',*meta,len(pts[m]),upper])
    print('Omission certificates',trace,flush=True)

    # U<135 now forces every witness to span. Price every common placement.
    pending = defaultdict(set)
    for k,x in left:
        for m,W,t in choices(k[4],k[3],x):
            pending[m].add((W,t))
    assert max(pending)<=8
    cards = json.loads(gzip.decompress((here/'Common.json.gz').read_bytes()))
    bills = defaultdict(list)
    for m,U,entries in cards:
        assert type(m)==int
        evaluate,meta = certificate(m,U,entries,True)
        bills[m].append((U,evaluate))
        out = []
        for W,t in pending[m]:
            if W<=U and (v:=evaluate(t))<0:
                out.append((W,t,v))
        for W,t,_ in out:
            pending[m].remove((W,t))
        trace.append(['COMMON',*meta,len(out),max((v for W,t,v in out),default='')])
    live = defaultdict(int)
    for k,x in left:
        cells = choices(k[4],k[3],x)
        passes = [(m,W,t) for m,W,t in cells if (W,t) in pending[m]]
        assert bool(passes)==any(all(W>U or f(t)>=0 for U,f in bills[m]) for m,W,t in reversed(cells))
        if passes:
            live[k] |= 1<<x
        else:
            removed[k,'COMMON'] |= 1<<x
    print('Placements left per m',[(m,len(p)) for m,p in sorted(pending.items())])
    return live,removed,trace,pending

def projection(emit=False):
    source = here.parent/'active28/After.csv.gz'
    assert sha256(source.read_bytes()).hexdigest()=='5d98548f0058139fc4ebdbd9f34e617a77358eb7e204bd351d2b6b1eac3ba21f'
    data = read(source)
    assert counts(data)==(152,10,574,5319)
    keep,removed,trace,pending = cut(data)
    def output(filename,header,lines):
        # Plain LF CSV and deterministic gzip, separate from the input directory.
        import io
        dest = here/filename
        stream = io.StringIO()
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow(header)
        writer.writerows(lines)
        raw = stream.getvalue().encode()
        if emit:
            if dest.suffix=='.gz':
                with dest.open('wb') as o, gzip.GzipFile(fileobj=o,filename='',mode='wb',mtime=0) as f:
                    f.write(raw)
            else:
                dest.write_bytes(raw)
        assert (gzip.decompress(dest.read_bytes()) if dest.suffix=='.gz'
                else dest.read_bytes())==raw

    output('Prices.csv','stage m Wcap columns minimum placements adjusted_upper'.split(),trace)
    output('Removed.csv.gz',HEADER[:6]+['removed_mask','lemma'],
           ((*k,v,tag) for (k,tag),v in sorted(removed.items())))
    output('After.csv.gz',HEADER,((*k,v,*extremes(v),v>>67&16383) for k,v in sorted(keep.items())))
    # Expand the streams separately. Recheck the support condition on every bit.
    def expand(d):
        return {(*k,i) for k,v in d.items() for i in range(153) if v>>i&1}
    initial = expand(data)
    alive = expand(read(here/'After.csv.gz'))
    groups = {}
    places = set()
    for point in alive:
        H,a,E,D,e,j,X = point
        orders = [n for n,L in [(28,127),(29,128)]
                  if a-n>=j-1 and 8*a+E>=2*(L+8*(a-n))]
        assert orders==[29]
        g = (a,4*a+E//2,4*a+e//2,j)
        keys,xs = groups.setdefault(g,(set(),[]))
        keys.add(point[:6])
        xs.append(X)
        for m,W,t in choices(e,D,X):
            if (W,t) in pending[m]:
                places.add((e,D,X,m,t[0]-e,t[4],W))
    output('Placements.csv.gz','e D X m c T Wcap'.split(),sorted(places))
    assert {p[:3] for p in places}=={(p[4],p[3],p[6]) for p in alive}
    lost = set()
    totals = defaultdict(lambda:[0,0])
    with gzip.open(here/'Removed.csv.gz','rt') as f:
        for row in list(csv.reader(f))[1:]:
            k = tuple(map(int,row[:6]))
            x = int(row[6])
            removed_bits = {(*k,i) for i in range(x.bit_length()) if x>>i&1}
            assert removed_bits and lost.isdisjoint(removed_bits)
            lost.update(removed_bits)
            totals[row[7]][0] += 1
            totals[row[7]][1] += len(removed_bits)
    assert lost.isdisjoint(alive) and lost|alive==initial
    # Also check both publications together against the previous H38 checkpoint.
    earlier = read(here.parent/'After.csv.gz')
    previous = set()
    with gzip.open(here.parent/'active28/Removed.csv.gz','rt') as f:
        for row in list(csv.reader(f))[1:]:
            previous.update((*map(int,row[:6]),i) for i in bits(int(row[6])))
    assert previous.isdisjoint(initial) and previous|lost|alive==expand(earlier)
    output('Groups.csv','a U I j records pairs Xmask Xmin Xmax'.split(),
           ((*k,len(keys),len(xs),sum(2**i for i in set(xs)),min(xs),max(xs))
            for k,(keys,xs) in sorted(groups.items())))
    assert dict(totals)=={'OMIT':[18,70], 'LAST126':[29,168], 'LAST127':[16,76],
                          'SPAN128':[135,1666], 'COMMON':[376,2720]}
    assert counts(keep)==(30,4,55,619)
    assert set(groups)=={(29,u,i,1) for u in range(128,132) for i in range(u,132)}
    assert Counter(q[3] for q in places)=={0:268,1:141,2:70}
    assert len(trace)==27 and sum(z[5] for z in trace[2:])==9855
    assert all(z[-1]<0 for z in trace)
    print(dict(totals))
    print('H38',counts(data),'to',counts(keep),'groups by a,U,I,j',len(groups))
    print('Placement rows',len(places))

if __name__=='__main__':
    assert sys.argv[1:] in ([],['--emit'])
    projection(bool(sys.argv[1:]))
