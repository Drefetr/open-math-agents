"""Produce the record, group, endpoint and origin catalogues. See JointProof.md."""
import csv, gzip, sys
from collections import defaultdict, namedtuple
from pathlib import Path
from Advance import orders,hit,excess,PARENT,incidence

def origins():
    with open(PARENT/'simultaneous_selection'/'Open33.csv') as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==514
    excluded=incidence()
    for i,z in enumerate(rows):
        a,e,d,x,t,u=map(int,(z[k] for k in ('a','e','D','X_min','defect_mask','slack_mask')))
        why='open'
        if a==24:why='order24'
        elif a==25 and e>18:why='order25'
        elif e<excess(a):why='excess'
        elif (a,e,d) in excluded:why='incidence'
        elif e>22 or (e>=20 and d-e>=8):why='restart'
        es=[int(j) for j in z['E_values'].split('|') if int(j)>=16 and why=='open']
        assert bool(es)==(why=='open')
        yield i,a,e,d,x,t,u,es,why

def emit(path):
    with open(path,'w') as f:
        for i,a,e,d,x,t,u,es,_ in origins():
            for E in es:
                print(i,a,e,d,E,x,t,u,file=f)

def save(directory,name,header,rows):
    with (directory/name).open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(header.split())
        w.writerows(rows)

def check(v):
    r=67-v.H-v.a
    c=v.D-v.e-v.u
    assert 0<=r<=9 and 0<=v.u and v.E<=v.e<=v.D and (v.e-v.E)%2==0
    assert v.j<=v.hit==hit(v.a,v.E)
    assert v.X==v.P+v.B+v.C+v.N and v.H>=v.P+v.m and v.P>=v.B>=v.C>=v.N>=0
    assert v.Xmax>=v.X and v.m==v.m5+v.m6+v.m7
    assert v.X>80 and not v.near or v.X<=80 and v.near&-v.near==1<<(v.X-67)
    assert v.m+r<=2 or c>=12
    assert 8*r+v.t-v.sI==v.cAI+2*v.mII+v.mIH
    assert 5*v.m5+6*v.m6+7*v.m7==c-v.cAI+2*v.mHH+v.mIH
    core=v[v._fields.index('n8'):v._fields.index('n13')+1]
    assert sum(core)==v.a and sum(i*n for i,n in enumerate(core))==v.E
    loss=1-(v.u+v.sI+v.X)%2
    if v.H==42 and v.e==28:
        assert v.D==28 and v.u==v.aa==v.m==0
        light=42-v.P
        n=v.P-v.B
        need=18-3*n
        loss=max(loss,6-n-2*light,(need-5*light+3)//4,(need-6*light+2)//3)
        loss+=(1+v.X+loss)%2
        assert loss<=min(3*light,14*light-need)
    assert not loss or v.m5+v.m6 or v.H>v.m+v.P
    assert 0<=5*v.a-v.D-2*v.aa-v.rich<=5*r-v.t+9*(v.H-v.P)-v.m5-2*v.m6-3*v.m7-loss
    assert v.rich<=7*v.P-v.B-v.C-v.N
    debt=v.D+v.u+v.t+v.sI
    W=18*67-debt+2*v.X+3*v.m5+2*v.m6+v.m7-2*loss
    Q=522*67-29*debt+44*v.X+8*v.P+4*v.B+76*v.m5+52*v.m6+26*v.m7
    Q-=loss*(50 if v.m5 else 52 if v.m6 else 58)
    bare=5*(v.a+r)-v.D-v.t+9*v.H+v.X-v.m5-2*v.m6-3*v.m7-loss
    assert W%2==0 and bare%2==0 and W-bare==13*67-v.u-v.sI-4*(v.H-v.m)+v.X-loss
    return r,v.a+v.E,c,(v.e-v.E)//2,5*v.a-v.e-v.u-2*v.aa,W,Q,loss

def pipe(values):
    return '|'.join(map(str,sorted(set(values))))

def build(folder,main,routes):
    d=Path(folder)
    byid=defaultdict(list)
    pairs=set()
    with open(routes) as f:
        lines=csv.reader(f)
        next(lines)
        for line in lines:
            i,H,a,E,D,e,j,X,u,t,c0=map(int,line)
            byid[i].append((H,a,E,D,e,j,X,u,t,c0))
            pairs.add((H,a,E,D))
    results=[]
    for i,a,e,d0,x,t,u,es,why in origins():
        g=byid[i]
        assert why=='open' or not g
        if not g and why=='open':why='no_route'
        for H,A,E,D,b,j,X,y,z,c0 in g:
            assert a==A and E in es and e>=b and d0>=D and X>=x
            assert u>>(d0-e-c0)&1 and c0>=D-b-y and 2*(d0-D)>=e-b+c0-(D-b-y)
            assert z<t.bit_length()
        results.append((i,a,e,d0,why,pipe(es),pipe(z[2] for z in g),pipe(z[0] for z in g),
                        len({z[:4] for z in g}),len(g),min((z[6] for z in g),default='')))
    save(d,'OriginalRoutes.csv','id a e0 D0 status inputE possibleE possibleH states records minX',results)
    print('Original triples',len(results),'remaining',sum(map(bool,byid.values())),'states',len(pairs))
    with open(main) as f:
        lines=csv.reader(f)
        header=next(lines)
        V=namedtuple('V',header)
        rows=[V(*map(int,line)) for line in lines]
    index={v[:6] for v in rows}
    assert len(index)==len(rows) and all(z[:6] in index for g in byid.values() for z in g)
    header+='r T c i K W Q loss'.split()
    save(d,'Residual.csv',' '.join(header),(tuple(v)+check(v) for v in rows))
    for source,name in ((d/'Residual.csv','Residual.csv.gz'),(Path(routes),'Routes.csv.gz')):
        (d/name).write_bytes(gzip.compress(source.read_bytes(),mtime=0))
    groups=defaultdict(list)
    strata={'all':rows}
    for h in range(33,44):strata['H'+str(h)]=[v for v in rows if v.H==h]
    for E in (20,22,24):strata[f'H43_E{E}']=[v for v in rows if v.H==43 and v.E==E]
    for x in range(67,81):strata['X'+str(x)]=[v for v in rows if v.near>>(x-67)&1]
    for a in (24,25):strata['a'+str(a)]=[v for v in rows if v.a==a]
    for r in (0,1):strata['r'+str(r)]=[v for v in rows if v.a+v.H==67-r]
    strata['single_guaranteed']=[v for v in rows if v.hit==1]
    strata['single_outer']=[v for v in rows if v.j==1]
    keys={z[:6] for g in byid.values() for z in g}
    strata['original33_route']=[v for v in rows if v[:6] in keys]
    def summary(g,exact=None):
        s={v[:4] for v in g}
        lo=exact if exact and g else min((v.X for v in g),default=None)
        hi=exact if exact and g else max((v.Xmax for v in g),default=None)
        return (len(s),len({v[:3] for v in g}),len(g),len({v[:4] for v in g if v[:6] in keys}),lo,hi,
                min((v.E for v in g),default=None),max((v.E for v in g),default=None),
                max((v.D for v in g),default=None),max((v.e for v in g),default=None),
                pipe(v.j for v in g),lo-1 if lo else None)
    fields='states groups records from33 Xmin Xmax Emin Emax Dmax emax j sufficient_cap'
    save(d,'Strata.csv','stratum '+fields,((k,*summary(g,int(k[1:]) if k.startswith('X') else None)) for k,g in strata.items()))
    for v in rows:groups[v[:3]].append(v)
    save(d,'Groups.csv','H a E witness_orders '+fields,((*k,pipe(orders(*k[1:])),*summary(g)) for k,g in sorted(groups.items())))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    if len(sys.argv)==2:emit(sys.argv[1])
    else:build(*sys.argv[1:])
