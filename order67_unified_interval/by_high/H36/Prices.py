"""Integer certificate replay, with no saturated-root repair constraint."""
import gzip
import json
from collections import defaultdict

from Domains import here, orders, planes, value, basis
from Tight import sharpen
from Detailed import detailed
from All import summed
from Final import end

SCALE = 10**16
LAYERS = ('Shared', 'Roots', 'Long', 'Single')
FINAL = (31,24,24,24,1)


def width_C(g,v):
    r=31-g[0]
    return 18*g[0]-2*v['D']+v['e']+min(10*r+v['S'],26*r-v['S'])+26*g[1]-v['T']


def group(t,v):
    k,X,m,c,S,T=t
    a,E,D,e,j=k
    poss=orders(a,E)
    assert any(a-n>=j-1 for n in poss)
    hit=a-min(poss)+1
    assert hit>2 or E<=42
    split='base'
    if a>=30 and m==0 and j==hit==1 and D<a:
        split='small'
        if a==31 and e<=26:
            assert c==S==T==0 and 24<=E<=e<=D and 7*E<6*a
            if D==24:
                assert k==FINAL
                return None
            split=str(D) if D<27 else '27-30'
    assert k!=FINAL
    return a,m,j,hit,split


def layer(key):
    a,m,j,hit,split=key
    if split in ('25','26','27-30'):
        return 3
    if split=='base' and (a<30 or hit==1):
        return 0
    return 1 if a==30 or m>1 else 2


def regular(key,vs,chain):
    """Test a common cap at every step against every original placement."""
    g=key[:4]
    a,m,j,hit=g
    n=layer(key)
    if n:
        assert a in (30,31)
        assert hit!=1 or all(v['D']<a and v['e']>=20 for v in vs)
    if n>=2:
        assert a==31 and m<=1
    if n==3:
        assert g==(31,0,1,1)
    U=max(-v['upper'] for v in vs)
    V=max(width_C(g,v) for v in vs)
    B=140
    trace=[]
    for i,(u,b,w,p) in enumerate(chain):
        assert all(type(x)==int for x in (u,b,w))
        assert B>=0 and (u,b,w)==(U,B,V)
        model=(basis,sharpen,detailed,summed)[n](*g,U,B,*([V] if n else []))
        test=planes(*model,p,SCALE)
        low=min(value(test,v) for v in vs)
        B=-low//(2*SCALE)
        assert B<b
        trace.append([*key,LAYERS[n],i,U,b,V,len(vs),low,B])
    assert B<0
    return trace


def check_regular(rows):
    groups=defaultdict(list)
    for t,v in rows:
        key=group(t,v)
        if key is not None:
            groups[key].append(v)
    assert len(groups)==50 and sum(map(len,groups.values()))==17232
    data=json.loads(gzip.decompress((here/'Separation.json.gz').read_bytes()))
    trace=[]
    for key,n,chain in data:
        key=tuple(key)
        assert n==layer(key)
        trace.extend(regular(key,groups.pop(key),chain))
    assert not groups and len(trace)==53
    return trace


def check_final(rows):
    """Independent of all nonfinal prices. Start from the degree bound."""
    options={}
    for (k,X,m,c,S,T),v in rows:
        if k!=FINAL:
            continue
        assert (m,c,S,T)==(0,0,0,0) and X not in options
        assert width_C((31,0,1,1),v)==534 and orders(31,24)==(31,)
        options[X]=v
    assert set(options)==set(range(85,105))
    target={(K,X) for K in range(6,10) for X in options}
    data=json.loads(gzip.decompress((here/'Closure.json.gz').read_bytes()))
    trace=[]
    for K,lo,hi,chain in data:
        assert all(type(x)==int for x in (K,lo,hi)) and lo<=hi
        for X in range(lo,hi+1):
            target.remove((K,X))
        vs=[options[X] for X in range(lo,hi+1)]
        B=(31*5-24)//2
        caps=[B]
        for i,(U,b,p) in enumerate(chain):
            assert type(U)==type(b)==int and b==B>=0
            assert U==max(-v['upper'] for v in vs)
            model=end(31,0,1,1,U,B,534,K)
            test=planes(*model,p,SCALE)
            scores=[value(test,v) for v in vs]
            low=min(scores)
            B=-low//(2*SCALE)
            assert B<b
            trace.append([K,lo,hi,i,U,b,len(vs),low,B])
            vs=[v for v,s in zip(vs,scores) if s<=0]
            caps.append(B)
        assert B<0 and not vs
        print('K',K,'X',lo,hi,'B caps',caps,flush=True)
    assert not target and len(trace)==14
    return trace
