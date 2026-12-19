"""Independent checks for the inactive order-25 overlay. No imported agent code."""
from collections import Counter, defaultdict
from csv import DictReader
from functools import cache
from gzip import open as gzopen
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / 'hall/edge110/round5/one_inactive'
PRICE = {8:60, 9:120, 10:120, 11:90, 12:-420}
TOP = {8:17, 9:13, 10:8, 11:5, 12:2, 13:0}
CAP = {(8,17):21, (9,13):18, (9,12):26, (9,11):30, (10,8):24,
       (10,7):30, (10,6):33, (10,5):35, (11,5):22, (11,4):26}


def rows(path):
    with (gzopen if path.suffix=='.gz' else open)(path,'rt') as f:
        yield from DictReader(f)


@cache
def floor(d, added=0, private=0):
    # Enumerate final unhit order. Each extra private vertex consumes a slot.
    costs=[]
    for n in range(added, TOP[d]+1):
        q=42+added-n
        slots=CAP.get((d,n), d*min(5,14-d))-private
        costs.append(2*q+max(0,q-slots))
    return min(costs)


@cache
def payment(d, partners, t):
    gain=0
    for subset in range(1,1<<len(partners)):
        selected=[v for i,v in enumerate(partners) if subset>>i&1]
        if any(h>1 or block for p,h,block in selected):
            continue
        n=len(selected)
        if n+d<=13:
            gain=max(gain, floor(d+n)-2*sum(13-p for p,h,b in selected)-floor(d))
        if sum(h for p,h,b in selected)<=1-t:
            gain=max(gain, floor(d,n)-floor(d))
    if d in (9,10) and any(h==1 or (h==2 and p<=9) for p,h,b in partners):
        gain=max(gain, floor(d,0,1)-floor(d))
    assert 60%(13-d)==0
    return 60*gain//(13-d)


def independent(k):
    # Exact Venn cells of two or three neighbourhoods. Zero or one marked spoke.
    pairs=list(combinations(range(k),2))
    best=[10**6,10**6]
    for ds in combinations_with_replacement(PRICE,k):
        base=120-sum(PRICE[d] for d in ds)
        for hs in product(range(9),repeat=len(pairs)):
            if sum(hs)>=9:
                continue
            for triple in range(1 if k==2 else 1+min(hs)):
                if sum(ds)-sum(hs)+triple>25-k:
                    continue
                singles=[ds[i]+triple-sum(h for h,e in zip(hs,pairs) if i in e)
                         for i in range(k)]
                if min(singles)<0:
                    continue
                choices=[(-1,*ij) if h==1 else (-1,) for h,ij in zip(hs,pairs)]
                for blocked in product(*choices):
                    # A blocked unit needs a bare spoke. Separate unit cells
                    # need different spokes. Allow redundant choices at a triple.
                    if any((int(i in blocked) if triple else blocked.count(i))>d-8
                           for i,d in enumerate(ds)):
                        continue
                    star=[[] for _ in ds]
                    for (i,j),h,b in zip(pairs,hs,blocked):
                        star[i].append((ds[j],h,b==j))
                        star[j].append((ds[i],h,b==i))
                    for t in (0,1):
                        cost=base+60*sum(hs)+24*t*min(singles)
                        cost+=sum(payment(d,tuple(s),t) for d,s in zip(ds,star))
                        best[t]=min(best[t],cost)
    # Every pattern with sum of pair intersections >=9 already pays 300.
    assert max(best)<=120-k*max(PRICE.values())+60*9, (k,best)
    return best


def hall():
    for d,p in PRICE.items():
        assert (13-d)*(120*d-p)-60*floor(d)==1380-1320*(d-8)
        assert 120*d-p>=900
    # Enumerate degree multisets without compression by degree sum.
    classes=[[(sum(s),sum(PRICE[d] for d in s))
              for s in combinations_with_replacement(PRICE,i)] for i in range(14)]
    exact={k:independent(k) for k in (2,3)}
    claimed={(int(v['k']),int(v['marked_A'])):int(v['lower_x2']) for v in rows(SRC/'Hall.csv')}
    assert len(claimed)==105
    for k in range(14):
        for t in range(k+1):
            if k in exact and t<=1:
                assert exact[k][t]>=claimed[k,t]
            else:
                cap=25-k+(t if t>=2 else 0)
                least=10**6
                for (m,p),(b,q) in product(classes[t],classes[k-t]):
                    r=max(m+b-cap,0)
                    loss=60*(r+max(m+b-2*cap,0))+24*max(m-2*r,0)
                    least=min(least,120+loss-p-q)
                assert least==claimed[k,t]
            assert claimed[k,t]>=150*(k>=3)+39*t
    budget=25*1380+42*120
    assert budget<30*1320
    assert budget-28*1320==2580<15*150+39*9
    assert min(v for (k,t),v in claimed.items() if k>=5)+14*150>2580
    print('A3 Hall checks',len(claimed),'exact Venn minima',exact)


def private():
    # Check the splitter and all possible prescribed independent positions.
    checked=0
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for g in range(1<<len(pairs)):
            edges=[e for i,e in enumerate(pairs) if g>>i&1]
            if any((a,b) in edges and (b,c) in edges and (a,c) in edges
                   for a,b,c in combinations(range(n),3)):
                continue
            free=[s for s in range(1<<n) if not any(s>>a&s>>b&1 for a,b in edges)]
            assert any(not x&y and 5*x.bit_count()>=2*n and
                       2*x.bit_count()+y.bit_count()>n for x in free for y in free)
            if n!=4:
                continue
            for required in free:
                for red in range(1<<len(edges)):
                    # Encode spoke assignments by the mask of red vertices.
                    # A conflict of just one colour can be fixed by flipping
                    # all old edges while keeping the spokes fixed.
                    def works(s):
                        conflict=set()
                        for i,(a,b) in enumerate(edges):
                            if (s>>a&1)==(s>>b&1):
                                conflict.add((red>>i&1)^(s>>a&1))
                        return len(conflict)<=1
                    assert any(works(s) for s in range(16) if s&required==required)
                    checked+=1
    assert checked==2140
    print('A3 unhit prescriptions',checked)


def links():
    # Labelled triangle-free graphs. Grow by arbitrary independent neighbourhoods.
    def visit(adj):
        n=len(adj)
        if n==7:
            yield adj
            return
        for mask in range(1<<n):
            if any(mask>>i&1 and mask&a for i,a in enumerate(adj)):
                continue
            yield from visit([a|((mask>>i&1)<<n) for i,a in enumerate(adj)]+[mask])
    count=0
    for adj in visit([]):
        # Fix vertex 6 on the second side. Uncut edges are counted twice.
        assert any(sum((a & (s if s>>i&1 else ~s)).bit_count()
                       for i,a in enumerate(adj))<=2 for s in range(64))
        count+=1
    assert count==133501
    print('A3 seven-vertex link cuts',count)


def transfer():
    old=HERE.parents[1]/'round4'
    key='H a E D e j'.split()
    support=key+['aa','u','m']
    def read(v,names):
        return tuple(int(v[c]) for c in names)
    data={}
    for r in rows(old/'Support25.csv.gz'):
        H,E,e,D,B,u,m=read(r,'H E e D aa u m'.split())
        if x:=int(r['retained']):
            k=(H,25,E,D,e,1,B,u,m)
            assert k not in data
            data[k]=x
    baseline={read(r,key):int(r['retained_Xmask']) for r in rows(HERE.parent/'Records.csv.gz')
              if r['a']=='25' and int(r['H'])<42 and int(r['retained_Xmask'])}
    projected=defaultdict(int)
    partition=Counter()
    reasons=defaultdict(set)
    for r in rows(SRC/'Supports.csv.gz'):
        k=read(r,support)
        H,a,E,D,e,j,B,u,m=k
        x=data.pop(k)
        assert int(r['input_Xmask'])==x
        assert (int(r['K']),int(r['c']))==(125-e-2*B-u,D-e-u)
        if E<18:
            reason='floor'
        else:
            projected[k[:6]] |= x
            if e==18:
                reason='carry'
            elif e==20 and B<=3:
                reason='Three' if B==3 else 'Small'
            else:
                assert (e,B) in ((20,4),(22,3))
                reason='Hall'
        assert r['reason']==reason and int(r['retained_Xmask'])==(x if reason=='carry' else 0)
        partition[reason]+=1
        reasons[k[:6]].add(reason)
    assert not data and projected==baseline
    cut={k:x for k,x in baseline.items() if k[4]>18}
    assert (len(cut),sum(x.bit_count() for x in cut.values()))==(408,6884)
    for r in rows(SRC/'Intake.csv'):
        k=read(r,key)
        assert int(r['input_Xmask'])==cut.pop(k) and r['retained_Xmask']=='0'
        assert set(r['certificate'].split('+'))==reasons[k]
    assert not cut
    kept={k:x for k,x in baseline.items() if k[4]==18}
    assert (len(kept),sum(x.bit_count() for x in kept.values()))==(153,3012)
    print('A3 support partition',sorted(partition.items()),'standalone live',len(kept),3012)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    private()
    hall()
    transfer()
    links()
