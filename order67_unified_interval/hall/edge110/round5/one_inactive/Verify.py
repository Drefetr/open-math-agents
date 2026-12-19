#!/usr/bin/env python3
"""Overlay on the round-four retained record and support masks. Python 3.11+."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path
import csv
import gzip
import io
import subprocess
import sys
import Hall

if not __debug__:
    raise RuntimeError('Use assertions')

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OLD = ROOT/'integration/round4'
KEY = 'H a E D e j'
EMIT = sys.argv[1:]==['--emit']
INF = 10**9


def read(path):
    with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as f:
        yield from csv.DictReader(f)


def table(name, header, rows):
    stream = io.StringIO()
    writer = csv.writer(stream,lineterminator='\n')
    writer.writerow(header.split())
    writer.writerows(rows)
    data = stream.getvalue().encode()
    path = HERE/name
    zipped = name.endswith('.gz')
    if EMIT:
        path.write_bytes(gzip.compress(data,mtime=0) if zipped else data)
    stored = path.read_bytes()
    assert (gzip.decompress(stored) if zipped else stored)==data, name
    print(name, 'verified', data.count(b'\n')-1, 'rows')


def key(row):
    return tuple(int(row[x]) for x in KEY.split())


def live():
    records = {}
    for r in read(OLD/'Records25.csv'):
        k = key(r)
        mask = int(r['retained'])
        assert mask & ~int(r['Xmask'])==0
        if mask:
            assert 34<=k[0]<=41 and k[1]==25 and k[5]==1 and k not in records
            records[k] = mask
    seen = set()
    other = 0
    for r in read(OLD/'Reduced.csv.gz'):
        k = key(r)
        if k[0]==41 and k[1]==26:
            other += 1
        if k[1]==25 and k[0]<=41:
            m = records[k]
            assert k not in seen
            seen.add(k)
            assert ((m & -m).bit_length()-1,m.bit_length()-1,(m>>67)&16383)==tuple(
                int(r[x]) for x in ('Xmin','Xmax','near'))
    assert seen==records.keys() and other==1805
    supports = {}
    joined = defaultdict(int)
    for r in read(OLD/'Support25.csv.gz'):
        mask = int(r['retained'])
        if not mask:
            continue
        k = key(dict(r,a=25,j=1))
        b,u,m = map(int,(r['aa'],r['u'],r['m']))
        full = k+(b,u,m)
        assert full not in supports and mask & ~int(r['Xmask'])==0
        assert mask.bit_length()-1<=4*(k[0]-m)
        supports[full] = mask
        joined[k] |= mask
    assert sum((v.bit_length() - ((v&-v).bit_length()-1))>v.bit_count()
               for v in supports.values())==832
    assert joined==records and len(supports)==108373 and len(records)==1128
    return records,supports


def structural(k):
    h,a,E,D,e,j,b,u,m = k
    assert 16<=E<=e<=22 and E%2==e%2==0
    if E==16:
        return 'floor'
    if e==18:
        return 'carry'
    if e+2*b>=28:
        return 'Hall'
    if e==22:
        assert b<=2 and 125-e-2*b-u < (104,102,100)[b]
        return 'weight22'
    assert e==20 and b<=3
    return 'Three' if b==3 else 'Small'


def apply(records,supports):
    joined = defaultdict(int)
    refs = defaultdict(set)
    def fine():
        for full,mask in supports.items():
            k = full[:6]
            b,u,m = full[6:]
            reason = structural(full)
            keep = mask if reason=='carry' else 0
            assert keep & ~mask==0
            joined[k] |= keep
            refs[k].add(reason)
            yield (*full,k[3]-k[4]-u,125-k[4]-2*b-u,mask,keep,reason)
    table('Supports.csv.gz',KEY+' aa u m c K input_Xmask retained_Xmask reason',fine())
    def coarse():
        for k,mask in records.items():
            out = joined[k]
            assert (out & ~mask)==0
            assert out==(mask if k[2]==k[4]==18 else 0)
            yield (*k,mask,out,'+'.join(sorted(refs[k])))
    table('Records.csv',KEY+' input_Xmask retained_Xmask certificates',coarse())
    assert joined.keys()==records.keys()
    # The round-five review universe has already applied E >= 18 on 25 lows.
    # Offer exactly the live post-floor deletions, with the singular certificate field.
    delta = [row for row in coarse() if row[2]>=18 and row[6]!=row[7]]
    assert len(delta)==408 and sum(row[6].bit_count() for row in delta)==6884
    table('Intake.csv',KEY+' input_Xmask retained_Xmask certificate',delta)
    def metrics(x):
        return (len({k[:3] for k in x}),len({k[:4] for k in x}),
                len(x),sum(v.bit_count() for v in x.values()))
    def stats():
        for h in (41,*range(40,33,-1),0):
            x,y = [{k:v for k,v in z.items() if not h or h==k[0]}
                   for z in (records,supports)]
            for stage in ('input','floor','e20','e22'):
                if stage!='input':
                    idx,n = {'floor':(2,16),'e20':(4,20),'e22':(4,22)}[stage]
                    x,y = [{k:v for k,v in z.items() if k[idx]!=n} for z in (x,y)]
                mm = metrics(x)
                sm = metrics(y)[2:]
                if h in (0,41):
                    print('H',h or 'all',stage,mm,sm)
                yield (h,stage,*mm,*sm,min((m&-m).bit_length()-1 for m in x.values()),
                       max(m.bit_length()-1 for m in x.values()))
            assert x=={k:v for k,v in joined.items() if v and (not h or h==k[0])}
    table('Counts.csv','H stage groups states records record_bits supports support_bits Xmin Xmax',stats())
    assert metrics({k:v for k,v in joined.items() if v and k[0]==41})==(1,33,33,951)
    assert metrics({k:v for k,v in joined.items() if v})==(8,153,153,3012)


def types():
    for p in range(5,14):
        for b in range(min(5,13-p)+1):
            if p+b<6:
                continue
            for t in range(p+1):
                for a in range(b+1):
                    for s in range(b-a+1):
                        # Marked and bare into A, marked and bare to mixed,
                        # bare to pure. All other adjacencies of x are absent.
                        yield p+b,p,t+a,t,a,p-t,s,b-a-s


@cache
def max_price(n):
    if not n:
        return {0:0}
    out = {}
    for D,p in max_price(n-1).items():
        for d,q in Hall.P.items():
            out[D+d] = max(out.get(D+d,-INF),p+q)
    return out


def loss(D,L,U):
    h = max(0,D-U)
    return 60*(h+max(0,D-2*U))+24*max(0,L-2*h)


@cache
def placed(Z,p,k,t):
    # The SAME marked t-set and bare (k-t)-set are used in all 25 links.
    # Aggregate directed hits in the t marked centres, zero at bare centres,
    # and the complementary hits in the remaining 25-k centres.
    ans = INF
    for I in range(10 if t==p else 0,1+min(t*(p-3),2*(t*t//4)),2):
        for L,v in max_price(t).items():
            if L<I:
                continue
            for R,w in max_price(k-t).items():
                if not 8*(25-k)<=200+Z-L-R<=12*(25-k):
                    continue
                ans = min(ans,120-v-w+loss(I,I,t)+loss(L-I+R,L-I,25-k))
    return max(ans,C[k,t])


@cache
def choices(m,edge):
    a,s = int(edge=='marked'),int(edge=='bare')
    result = {}
    for p in range(5,8):
        for t in range(p-a+1):
            internal = p-a-t
            if internal>m-1:
                continue
            for b in range(6,14-p):
                for k in range(t,t+b-s+1):
                    obj = (t,internal%2)
                    # Subtract the old base with sign, then replace its reserve.
                    new = base(k)+(C[k,t]-base(k))-150*(k>=3)
                    result[obj] = min(result.get(obj,INF),new)
    return result


def base(k):
    return 2*((60,0,0,78)[k] if k<=3 else 270+240*(k-4))


@cache
def mixed(m,r,s,none):
    # Demand by marked edges to A and parity of mixed-mixed degree sum.
    if not r+s+none:
        return {(0,0):0}
    if none:
        edge,rest = 'none',mixed(m,r,s,none-1)
    elif s:
        edge,rest = 'bare',mixed(m,r,s-1,0)
    else:
        edge,rest = 'marked',mixed(m,r-1,0,0)
    result = {}
    for (v,par),x in rest.items():
        for (w,odd),y in choices(m,edge).items():
            key = v+w,par^odd
            result[key] = min(x+y,result.get(key,INF))
    return result


def placements(supports):
    rows = list(types())
    assert len(rows)==len(set(rows))==2430
    assert {p for d,p,*_ in rows}==set(range(5,14))
    table('Types.csv','id d p k marked_A bare_A marked_mixed bare_mixed bare_pure',
          ((i,*row) for i,row in enumerate(rows)))
    data = defaultdict(list)
    for full,mask in supports.items():
        h,a,E,D,e,j,b,u,m = full
        if (h,e)==(41,20):
            data[b,u,D-e-u,m].append((E,mask))
    assert len(data)==692
    summary = Counter()
    details = Counter()
    def cases():
        # One bitset per decision and bound. It indexes Types.csv, never X.
        for (b,u,c,m),masks in sorted(data.items()):
            Z = 20+2*b
            budget = 39540-1320*Z-900*u
            classes = defaultdict(int)
            for i,(d,p,k,t,a,r,s,f) in enumerate(rows):
                assert t+r==p and k==t+a and d==p+a+s+f
                x = placed(Z,p,k,t)
                remaining = c-t
                y = -1
                if r+s>m or f>41-m or not 0<=remaining<=7*m-r:
                    why = 'adjacency'
                elif m and remaining+r<3*m+2:
                    why = 'cut'
                else:
                    y = mixed(m,r,s,m-r-s).get((remaining,0),-1)
                    if y<0:
                        why = 'mixed'
                    elif x==INF:
                        why = 'link'
                    else:
                        assert y>=39*remaining
                        value = x+150*(15-int(k>=3))+y
                        assert value>=2250+39*c
                        details['priced'] += 1
                        details['improved'] += x>C[k,t]
                        details['additional'] += value-x+C[k,t]<=budget<value
                        if value>budget:
                            why = 'price'
                        elif b<=2:
                            why = 'Small'
                        else:
                            assert b==3
                            why = 'Three'
                classes[why,x if x<INF else -1,y] |= 1<<i
                summary[why] += 1
            union = 0
            for (why,x,y),bits in sorted(classes.items()):
                assert not union & bits
                union |= bits
                valid = x>=0 and y>=0
                # k>=3 may vary within a class. Split before restoring N.
                for n in (0,1):
                    group = bits & flags[n]
                    if not group:
                        continue
                    val = x+150*(15-n)+y if valid else -1
                    if why=='price':
                        assert val>budget
                    yield (b,u,c,m,hex(group),x,y,val,budget,why,0)
            assert union==(1<<len(rows))-1
            assert all(mask for E,mask in masks)
    flags = [sum(1<<i for i,row in enumerate(rows) if (row[2]>=3)==n)
             for n in (0,1)]
    table('Cases.csv.gz','aa u c m type_bits x_x2 mixed_extra_x2 total_x2 budget_x2 reason retained_Xmask',cases())
    assert sum(summary.values())==len(data)*len(rows)
    assert details=={'priced':328175,'improved':41763,'additional':428}
    print('Shared low',dict(details))
    print('H41 e20 geometry and type counts',sorted(summary.items()))


def ranges(supports):
    out = []
    for b,u in sorted({(k[6],k[7]) for k in supports if k[0]==41 and k[4]==20}):
        for E in (16,18,20):
            group = [(k[3]-20-u,k[8],v) for k,v in supports.items()
                     if k[0]==41 and k[2]==E and k[4]==20 and k[6:8]==(b,u)]
            if group:
                cuts = sorted({c for c,m,mask in group})
                mixes = sorted({m for c,m,mask in group})
                out.append((41,25,E,20,b,u,105-2*b-u,' '.join(map(str,cuts)),
                            ' '.join(map(str,mixes)),len(group),sum(v.bit_count() for _,_,v in group),0))
    table('Ranges.csv','H a E e aa u K cuts mixed_counts supports input_bits retained_bits',out)


if __name__=='__main__':
    assert sys.argv[1:] in ([],['--emit'])
    for line in (HERE/'Inputs.sha256').read_text().splitlines():
        digest,path = line.split('  ')
        assert sha256((ROOT/path).read_bytes()).hexdigest()==digest,path
    for name in ('Hall','Small','Three','Four'):
        emit = ['--emit'] if EMIT and name in ('Hall','Small') else []
        subprocess.run([sys.executable,'-B',str(HERE/(name+'.py')),*emit],check=True)
    C = {(int(v['k']),int(v['marked_A'])):int(v['lower_x2']) for v in read(HERE/'Hall.csv')}
    records,supports = live()
    ranges(supports)
    placements(supports)
    apply(records,supports)
