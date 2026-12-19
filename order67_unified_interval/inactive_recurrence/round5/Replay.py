"""Verify integer price chains, partition coverage and mask joins."""
import sys,itertools
from collections import defaultdict
from multiprocessing import Pool
from Verify import *
import High,Peeling,Limit,Trim,Refine,Last,End,Next

def data(name):
    return json.loads(gzip.decompress((HERE/(name+'.json.gz')).read_bytes()))

def keyed(records):
    ans={tuple(k):p for k,p in records}
    assert len(ans)==len(records)
    return ans

def step(sys,U,B,target,p):
    assert target in ('width','B')
    t=verify(sys,p,target)
    if target=='B':
        assert t<2*B
        return U,t//2
    assert t<U
    return t//2*2,B

def proof(rec):
    g,P=rec
    U,B=1478,135
    pars=params(g)
    for target,p in P:
        U,B=step(system(g,U,B,pars),U,B,target,p)
    return g,(U,B)

def trial(rec):
    key,mask,P,answer=rec
    if sum(key[:2])>=24:
        assert not answer and not P
        return key,0
    m,U,b=Trim.keybound(*key,mask)
    U=min(U,1378 if m else 1386)
    B=25 if m else 27
    for target,p in P:
        sys=Trim.configure(m,U,B,b)
        if target in ('x','minusX'):
            b[target]=max(b[target],-verify(sys,p,target))
        else:
            U,B=step(sys,U,B,target,p)
    keep=0
    if min(U,B)>=0 and b['x']<=-b['minusX']:
        keep=mask&((2<<(-b['minusX']))-(1<<b['x']))
    assert keep==answer
    return key,keep

def fixed(rec):
    k,x,P=rec
    k=tuple(k)
    m,U,b=Refine.config(k,x)
    B=25 if m else 27
    for target,p in P:
        U,B=step(Refine.setup(m,U,B,b),U,B,target,p)
    assert not P or min(U,B)<0
    return (k,x),not P

def last(rec):
    k,x,K,P=rec
    k=tuple(k)
    U,B=Last.start(k,x)
    for target,p in P:
        U,B=step(Last.last(k,x,U,B,K),U,B,target,p)
    return (k,x,K),(U,B)

def end(rec):
    (k,x,K,lo,hi,gap,split),p=rec
    k=tuple(k)
    assert split in (-11,0,11) and 0<=lo<=hi
    t=verify(End.system_end(k,x,K,lo,hi,gap,split),p)
    assert t<0
    return (k,x,K,lo,hi,gap,split,t)

def work(pool,fn,items):
    results=pool.map(fn,items,chunksize=1)
    print(fn.__name__,len(results),flush=True)
    return results

def totals(rows):
    keys=[k for k,v in rows.items() if v]
    return len({k[:4] for k in keys}),len({k[:3] for k in keys}),len(keys),sum(v.bit_count() for v in rows.values())

def output(name,header,rows,write):
    f=io.StringIO()
    w=csv.writer(f,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    raw=f.getvalue().encode()
    path=HERE/name
    if write:path.write_bytes(raw)
    else:assert raw==path.read_bytes(),name

def transfer(pool):
    hist=domain()
    assert all(k[2]>=44 or k[5]<=2 for k in hist)
    assert all(k[2]<=24 for k,(_,v) in hist.items() if v and k[5]==1)
    assert all(v==0 or v%(1<<77)==0 for _,v in hist.values())
    assert all(k[2]>=44 or v%(1<<83)==0 for k,(_,v) in hist.items())
    assert totals({k:x for k,(x,v) in hist.items()})==(253,29,772,3666)
    assert totals({k:v for k,(_,v) in hist.items()})==(241,28,739,3448)
    G=set(groups())
    p=keyed(data('Proof'))
    assert set(p)==G
    result=dict(work(pool,proof,p.items()))
    remaining={g:v for g,v in result.items() if min(v)>=0}
    assert remaining=={(0,0,1):(1386,27),(0,1,1):(1378,25)}
    limit=data('Limit')
    assert len(limit)==2
    for m,P in enumerate(limit):
        g,pars=Limit.limits(m)
        U,B=remaining[g]
        for row in P:U,B=step(system(g,U,B,pars),U,B,'width',row)
        assert U<0
    jobs=Trim.jobset()
    t=data('Trial')
    assert len(jobs)==len(t) and set(jobs)=={tuple(k) for k,_,_ in t}
    trialmask=dict(work(pool,trial,[(tuple(k),jobs[tuple(k)],a,b) for k,a,b in t]))
    cells={(k,x) for k,v in trialmask.items() for x in range(v.bit_length()) if v>>x&1}
    fixedrows=work(pool,fixed,data('Fixed'))
    assert len(cells)==len(fixedrows) and set(dict(fixedrows))==cells
    stage={(k,x) for (k,x),ok in fixedrows if ok}
    assert all(k[1]==0 and k[0] in (18,20) for k,x in stage)
    expected={(k,x,K) for k,x in stage for K in range(6,10)}
    l=work(pool,last,data('Last'))
    assert len(l)==len(expected) and set(dict(l))==expected
    final={q:B for q,(U,B) in l if min(U,B)>=0}
    assert all(e==d and x%2==1 for (e,c,d),x,K in final)
    complete=set()
    for (k,x,K),b in final.items():
        for i,gap,side in itertools.product(range(b+1),(0,4),(-1,1)):
            complete.add((k,x,K,i,gap,side))
    ends=work(pool,end,data('End'))
    for k,x,K,lo,hi,gap,s,t in ends:
        for i in range(lo,hi+1):
            for side in ((-1,1) if not s else (s//11,)):
                complete.remove((k,x,K,i,gap,side))
    assert not complete
    print('Largest final integer upper bound',max(row[-1] for row in ends),flush=True)
    refs={}
    for k,(_,v) in hist.items():
        if not v:continue
        H,a,E,D,e,j=k
        if E>=44:
            refs[k]='High.csv'
            continue
        stages=set()
        for m in range(14):
            g=33-a,m,j
            if (k,v) not in keys(g):continue
            if g not in remaining:
                stages.add('Proof')
                continue
            for c in ((5,6,7) if m else (0,)):
                if D<e+c:continue
                key=e,c,D
                assert jobs[key]&v==v
                if e+c>=24:stages.add('Limit')
                elif not trialmask[key]&v:stages.add('Trial')
                else:
                    stages.add('Fixed')
                    for x in range(v.bit_length()):
                        if v>>x&1 and (key,x) in stage:
                            stages.add('Last')
                            if any((key,x,K) in final for K in range(6,10)):stages.add('End')
        refs[k]='+'.join(['Peeling',*sorted(stages)])
    assert len(refs)==739
    return refs,ends,result


import Placement

def price35(rec):
    g,P=rec
    U,B=1486,140
    pars=Next.base35(g)
    tests=[]
    for target,p in P:
        sys=system(g,U,B,pars,35)
        assert target in ('width','e','ext','x','D')
        if target!='width':
            for _,d in sys[0]:d['width']=d.get(target,0)
        w=verify(sys,p)
        prices=dict(zip(sys[2],p))
        # Reprice at each physical RHS using an upper bound on the
        # old numerator. Missing rows have zero coefficient.
        terms=[(j,prices[j]) for j in ('e','ext','x','D','T','S','u') if prices.get(j)]
        assert all(v<0 for k,v in terms)
        bound=(w+1)*scale-1-sum(sys[1].get(k,0)*v for k,v in terms)
        tests.append((target,bound,terms))
        if target=='width':U=min(U,w//2*2)
    return g,U,tests

def endpoint35(pool):
    p=keyed(data('Next'))
    assert set(p)==set(Next.scopes())
    hist=Next.read35()
    assert totals(hist)==(542,59,2181,11723)
    keep=dict.fromkeys(hist,0)
    fine=[]
    cheap={}
    for g,U,tests in work(pool,price35,p.items()):
        if U<0:continue
        r,m,j=g
        for k,V,e,z in Next.slice35(g):
            surviving=0
            for x in range(77,V.bit_length()):
                if not V>>x&1:continue
                for vals,choice in Placement.bounds(k,x,m):
                    if not Placement.applies(vals,tests):continue
                    surviving|=1<<x
                    record=(x,*choice,*k[3:])
                    group=k[:3]
                    if group not in cheap or record<cheap[group]:cheap[group]=record
            if surviving:
                keep[k]|=surviving
                fine.append((*k,m,cut(r,m),U,surviving))
    print('35 final',totals(keep),flush=True)
    assert all(not v&~hist[k] for k,v in keep.items())
    assert len(cheap)==totals(keep)[1]
    return keep,fine,cheap

def main(write=False):
    Peeling.verify_small()
    Peeling.verify_dense()
    assert High.table().encode()==(HERE/'High.csv').read_bytes()
    with Pool(5) as pool:
        refs,ends,result=transfer(pool)
        keep,fine,cheap=endpoint35(pool)
    key='H a E D e j '
    after34={k:v for k,(_,v) in domain().items() if v}
    assert set(after34)==set(refs)
    rows=[(*k,v,0,refs[k]) for k,v in after34.items()]
    rows.extend((*k,v,keep[k],'Next+Placement' if v!=keep[k] else 'keep') for k,v in Next.read35().items())
    output('Records.csv',key+'input_Xmask retained_Xmask certificate',rows,write)
    output('End.csv','e c D X K Bmin Bmax gap split upper',sorted([(*k,*v) for k,*v in ends]),write)
    output('Next.csv',key+'m cut_min width_cap retained_Xmask',sorted(fine),write)
    output('Cheapest.csv','H a E X c u m S m5 m6 m7 AI AM II IM MM D e j',
           [(*k,*cheap[k]) for k in sorted(cheap)],write)
    count=[]
    for label,h,pop in [('comparison',34,{k:x for k,(x,v) in domain().items()}),
            ('input',34,after34),('retained',34,{}),('input',35,Next.read35()),('retained',35,keep)]:
        for a in range(25,68-h):
            part={k:v for k,v in pop.items() if k[1]==a}
            count.append((label,h,a,67-h-a,*totals(part)))
        count.append((label,h,'all','',*totals(pop)))
    output('Counts.csv','stage H a r states groups records record_X',count,write)
    from Exterior import slots
    output('Slots.csv',key+'m input_submask cut_min u_max saturated_min',slots(),write)
    print('Verified both endpoints')

if __name__=='__main__':
    assert sys.argv[1:] in ([],['--write'])
    main(bool(sys.argv[1:]))
