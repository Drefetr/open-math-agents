"""Exact host-bound replay at H=39. Run with a directory containing the 8/9 seeds."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement
from functools import cache
from pathlib import Path
import csv
import gzip
import io
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
import Check as previous
import Hall, Prices, PriceAudit, Weight28
import Incidence, Scalar

scale, mass = 10**13, 20000


def seeds(cache_dir):
    data = (cache_dir/'seeds').read_bytes()
    assert sha256(data).hexdigest() == '8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    values = {8:[],9:[]}
    for line in data.splitlines():
        d,*row = map(int,line.split())
        assert row[d+2] & ~row[d] == 0
        values[d].append(row[d].bit_count()+row[d+2].bit_count())
    assert [(len(values[h]),min(values[h])) for h in (8,9)] == [(393,4),(6198,1)]


@cache
def mixed(m,c):
    # Independently enumerate the multiset and check the old placement relaxation.
    # The old superset permits t<c, which is harmless.
    if not m:
        options = {()} if not c else set()
    else:
        options = set()
        if 3*m+2<=c<=7*m:
            for hs in combinations_with_replacement((5,6,7),m):
                t = sum(hs)
                if t-c>m*(m-1) or (t-c)%2 or t+c<10*m:
                    continue
                if t+c==10*m and 5 not in hs and hs.count(6)<3:
                    continue
                options.add(hs)
    assert options == set(Prices.populations(m,c)),(m,c,options)
    return {sum(hs) for hs in options}


@cache
def candidates(e,D):
    # Keep every possible B_A here and independently check the least-B shortcut.
    allowed = defaultdict(list)
    for b in range(1+(44-e)//2):
        for c in range(1+D-e):
            u = D-e-c
            if not Hall.allows(e,b,u,c):
                continue
            for m in range(1+c//3):
                if not mixed(m,c):
                    continue
                if Weight28.allowed(140-D+c-2*b,b,c,m):
                    allowed[u,c,m].append(b)
    assert {(*t,min(bs)) for t,bs in allowed.items()} == set(previous.refinements(e,D))
    return allowed


def domain():
    data = (here.parent/'Through125.csv').read_bytes()
    assert sha256(data).hexdigest() == '61ab5e33195567ef3d20b03f2320906415da971a8ddf0dfa0fd4aa4758fc0dbe'
    rows = csv.reader(io.StringIO(data.decode()))
    assert next(rows)==previous.fields
    entries = [tuple(map(int,r)) for r in rows]
    assert previous.stats(entries)==(64,4,142,1394)
    projected = set()
    coverage = Counter()
    for H,a,E,D,e,j,mask,lo,hi,near in entries:
        assert (H,a,j)==(39,28,1) and E<=e and e in (28,30,32,34)
        assert previous.ends(mask)==(lo,hi,near)
        if e>=30:
            coverage[(112+E//2,112+e//2)] += mask.bit_count()
            projected.update((e,D,x) for x in previous.values(mask))
    assert len(projected)==414 and sum(coverage.values())==1116
    assert sum(v for (u,i),v in coverage.items() if u>=127)==702
    print("Host coverage by (U,I)",sorted(coverage.items()))
    groups = defaultdict(set)
    for e,D,x in sorted(projected):
        found = False
        for (u,c,m),bs in candidates(e,D).items():
            b = min(bs)
            rejected = Prices.fail(e,u,c,m,x,b)
            if rejected:
                assert PriceAudit.verify(e,u,c,m,x,b,rejected)>0
                continue
            for t in mixed(m,c):
                marked = 224+e+c+t
                ordinary = 13*(28+m)-u + 9*(39-m)+x
                width = 4*(ordinary//2)-marked
                cap = 1206-D-u+8*m-t+2*x
                assert width == cap-(cap-marked)%4
                groups[m].add((e,D,x,m,c,t,width))
                found = True
        assert found
    assert sorted(groups)==list(range(5))
    assert [len(groups[i]) for i in range(5)]==[239,359,257,111,12]
    return groups


def freeze(key):
    return tuple(map(freeze,key)) if isinstance(key,list) else key


def verify(m, points, chain, trace):
    cap = max(p[-1] for p in points)
    positive = max(504-D-(D-e-c)+26*m-t for e,D,x,_,c,t,W in points)
    count = Counter(pt[0] for pt in points)
    current = 7+8*m
    for row in chain:
        M,U,V,B,nxt,prices = row
        assert all(type(x) is int for x in row[:-1])
        assert (M,U,V,B) == (m,cap,positive,current) and 0<=B
        w = {freeze(key):value for key,value in prices}
        assert len(w)==len(prices) and all(type(x) is int for x in w.values())
        cols = Incidence.columns(m,U,V,B)
        eq = next(cols)
        assert all(k in eq or x<=0 for k,x in w.items())
        seen = set(eq)
        low = size = 0
        def price(f):
            return sum(v*w.get(k,0) for k,v in f.items())
        for tag,f in cols:
            assert all(type(x) is int for x in f.values())
            seen.update(f)
            low = min(low,price(f)+scale*f.get('B',0))
            size += 1
        assert w.keys() <= seen
        second = Scalar.audit(m,U,V,B,w,scale)
        assert second==low,(second,low)
        scores = []
        for pt in points:
            e,D,x,n,c,t,W = pt
            assert m==n
            direct = 28*w.get('A',0) + m*w.get('M',0) + (39-m)*w.get('Y',0)
            direct += (e+c)*(w.get('e',0)-w.get('u',0)+w.get('ext',0))
            direct += D*(w.get('u',0)+w.get('D',0)) + x*w.get('x',0)
            direct += t*(w.get('T',0)+w.get('ext',0))-2*B*w.get('B',0)
            assert direct == price(Incidence.rhs(pt,B))
            scores.append(direct)
        bound = max(scores)-mass*low
        assert bound//(2*scale)==nxt<B,(bound,nxt)
        trace.append((m,count[30],count[32],count[34],U,V,B,size,low,bound,nxt))
        print('price',trace[-1],flush=True)
        current = nxt
    assert current<0


def main():
    assert len(sys.argv) in (2,3)
    seeds(Path(sys.argv[1]))
    groups = domain()
    chains = json.loads(gzip.decompress((here/'Prices.json.gz').read_bytes()))
    trace = []
    for m,chain in zip(sorted(groups),chains,strict=True):
        verify(m,groups[m],chain,trace)
    out = io.StringIO()
    wr = csv.writer(out,lineterminator='\n')
    wr.writerow('m I127 I128 I129 Wcap Vcap B columns minimum adjusted next'.split())
    wr.writerows(trace)
    result = out.getvalue().encode()
    if len(sys.argv)==3:
        assert sys.argv[2]=='--emit'
        (here/'Bounds.csv').write_bytes(result)
    assert (here/'Bounds.csv').read_bytes()==result
    print("H39 host verified. All 978 placements excluded at I >= 127.")


if __name__=='__main__':
    main()
