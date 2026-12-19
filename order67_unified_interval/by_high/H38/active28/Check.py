"""Certify the 28-active exclusion and audit the partition of the full H38 input."""
import csv
import gzip
import io
import json
import sys
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from Matrix import HERE, TOTALS, price
from Audit import audit
from Placement import profiles
from Peeling import dense_cap, floor

HEADER = 'H a E D e j Xmask Xmin Xmax near'.split()
DIGEST = '0e875b1528b5d49fd0431cccc086c014813cc482fa3b6098f989d5f444e853ff'
SOURCE = HERE.parent/'After.csv.gz'

def freeze(x):
    return tuple(map(freeze,x)) if isinstance(x,list) else x

def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask -= low

def extremes(mask):
    return (next(bits(mask)),mask.bit_length()-1)

def counts(data):
    return (len({k[:4] for k in data}),len({k[:3] for k in data}),len(data),
            sum(x.bit_count() for x in data.values()))

def read(path):
    with gzip.open(path,'rt') as stream:
        header,*rows = csv.reader(stream)
    assert header == HEADER
    result = {}
    for row in rows:
        *k,mask,x,y,near = map(int,row)
        key = tuple(k)
        assert k[0]==38 and len(k)==6 and key not in result and 0<mask<2**153
        assert extremes(mask)==(x,y) and near==(mask>>67)&16383
        result[key] = mask
    return result

def cycle():
    pairs = list(combinations(range(5),2))
    links = 0
    for i in range(1<<10):
        graph = {edge for j,edge in enumerate(pairs) if i>>j&1}
        if any(set(combinations(t,2)) <= graph for t in combinations(range(5),3)):
            continue
        if any(all((s>>a ^ s>>b)&1 for a,b in graph) for s in range(16)):
            continue
        assert len(graph)==5 and all(sum(a in e for e in graph)==2 for a in range(5))
        links += 1
    assert links == 12

@cache
def exterior(m,c):
    # Reconstruct the general placement checker from internal edge counts.
    main = {(s,t) for s,t,*_ in profiles(1,m,c)}
    other = set()
    for i in range(min(m,13)+1):     # edges from the inactive low to mixed highs
        for a in range(min(13-i,c)+1):
            s = i+a
            if s<5 or floor(1,1,s)>2*s:
                continue
            b = c-a+i              # mixed cut
            if b>7*m:
                continue
            for z in range(dense_cap(m,b)+1):
                t = b+2*z
                if not 5*m<=t<=7*m or t+b<10*m:
                    continue
                if floor(m,0,t)>2*t or floor(m,0,b)>t+b:
                    continue
                if i+z>dense_cap(m+1,c) or c+s+t<floor(m+1,1,c):
                    continue
                other.add((s,t))
    assert main == other, (m,c,main^other)
    return sorted(main)

def domain(data):
    cases = defaultdict(set)
    for key,mask in data.items():
        H,a,E,D,e,j = key
        assert H==38 and a==28 and j==1 and 26<=E<=e<=34
        assert e+5<=D<=e+22 and not (E%2 or e%2)
        for x in bits(mask):
            assert x>=89
            for m in range(39-(x+3)//4):
                for c in range(5,D-e+1):
                    for s,t in exterior(m,c):
                        u = D-e-c
                        ext = e+c+s+t
                        cap = 1206-D-u-abs(s-8)+8*m-t+2*x
                        W = cap-(cap-ext)%4
                        dsum = 364-u+min(13,5+s)+13*m+9*(38-m)+x
                        assert W==4*(dsum//2)-224-ext
                        if D==31:
                            assert (E,e,c,m,s,t,u)==(26,26,5,0,5,0,0)
                        cases[m,W].add((e+c,D,x,s,t,u,ext))
    return cases

def verify(data):
    cases = domain(data)
    prices = json.loads(gzip.decompress((HERE/'Prices.json.gz').read_bytes()))
    by_m = defaultdict(list)
    for m,U,entries in prices:
        assert type(m) is int and 0<=m<=8 and type(U) is int
        by_m[m].append(U)
    assert len(prices)==14 and sum(len(set(v)) for v in by_m.values())==14
    groups = defaultdict(set)
    for (m,W),points in cases.items():
        cap = min(U for U in by_m[m] if U>=W)
        groups[m,cap].update(points)
    assert set(groups)=={(m,U) for m,U,_ in prices}
    trace = []
    for m,U,entries in prices:
        w = {freeze(k):v for k,v in entries}
        assert len(w)==len(entries)
        worst,columns = price(m,U,w)
        assert audit(m,U,w)==worst
        origin = sum(w.get(k,0)*n for k,n in zip('AIMY',(28,1,m,38-m)))
        def test(pt):
            val = origin+sum(w.get(k,0)*x for k,x in zip(TOTALS,pt,strict=True))
            ec,D,x,s,t,u,ext = pt
            z = defaultdict(int,w)
            alt = 28*z['A'] + z['I'] + 38*z['Y'] + m*(z['M']-z['Y'])
            alt += (z['D']+z['u'])*D + x*z['x'] + (z['S']+z['ext'])*s
            alt += (z['T']+z['ext'])*t + (z['e']+z['ext']-z['u'])*ec
            assert val == alt
            return val - 20000*worst
        pts = groups[m,U]
        upper = max(map(test,pts))
        assert upper<0
        boundary = sum(pt[1]==31 for pt in pts)
        trace.append([m,U,columns,len(pts),boundary,worst,upper])
        print(*trace[-1],flush=True)
    assert sum(row[4] for row in trace)==18
    print("distinct projected placements",sum(len(v) for v in groups.values()))
    return trace

def report(name,header,rows,emit):
    out = io.StringIO()
    writer = csv.writer(out,lineterminator='\n')
    writer.writerow(header)
    writer.writerows(rows)
    raw = out.getvalue().encode()
    path = HERE/name
    if emit:
        if name.endswith('.gz'):
            with path.open('wb') as dst, gzip.GzipFile(filename='',fileobj=dst,mode='wb',mtime=0) as f:
                f.write(raw)
        else:
            path.write_bytes(raw)
    found = path.read_bytes()
    assert raw==(gzip.decompress(found) if name.endswith('.gz') else found)

def run(emit):
    assert sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    data = read(SOURCE)
    branch = {k:v for k,v in data.items() if k[1]==28}
    after = {k:v for k,v in data.items() if k[1]==29}
    assert counts(data)==(216,15,714,6100)
    assert counts(branch)==(64,5,140,781)
    assert counts(after)==(152,10,574,5319)
    cycle()
    trace = verify(branch)
    report('Bounds.csv','m Wcap columns placements D31 minimum adjusted_upper'.split(),trace,emit)
    report('After.csv.gz',HEADER,
           ((*k,v,*extremes(v),(v>>67)&16383) for k,v in after.items()),emit)
    report('Removed.csv.gz',HEADER[:6]+['removed_mask','lemma'],
           ((*k,v,'C5' if k[3]==31 else 'STAR28') for k,v in branch.items()),emit)
    groups = defaultdict(dict)
    for (H,a,E,D,e,j),mask in after.items():
        groups[a,4*a+E//2,4*a+e//2,j][E,D,e] = mask
    summary = []
    for k,g in sorted(groups.items()):
        mask = 0
        for x in g.values():
            mask |= x
        summary.append([*k,len(g),sum(x.bit_count() for x in g.values()),mask,*extremes(mask)])
    report('Groups.csv','a U I j records pairs Xmask Xmin Xmax'.split(),summary,emit)
    # Re-read both gzip streams as sets of individual bits.
    def expand(table):
        return {(*k,i) for k,v in table.items() for i in range(153) if v>>i&1}
    kept = expand(read(HERE/'After.csv.gz'))
    lost = set()
    with gzip.open(HERE/'Removed.csv.gz','rt') as f:
        for row in csv.DictReader(f):
            ids = tuple(int(row[k]) for k in HEADER[:6])
            assert ids[1]==28 and row['lemma']==('C5' if ids[3]==31 else 'STAR28')
            for i in bits(int(row['removed_mask'])):
                bit = (*ids,i)
                assert bit not in lost
                lost.add(bit)
    assert lost==expand(branch) and kept.isdisjoint(lost) and kept|lost==expand(data)
    assert len(groups)==59
    print('H=38',counts(data),'removed',counts(branch),'left',counts(after))

if __name__=='__main__':
    assert sys.argv[1:] in ([],['--emit'])
    run(bool(sys.argv[1:]))
