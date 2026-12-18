"""Original H=33 to two completed successors. Integer outer projection."""
from collections import namedtuple, Counter, defaultdict
from functools import cache
from pathlib import Path
import gzip
import hashlib
import csv
import io
import sys
import Promote
import BeforeCompletion

HERE=Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit('Enable assertions')
STABILITY=HERE.parents[1]/'active_contacts'/'stability.csv'
if '--stability' in sys.argv:
    STABILITY=Path(sys.argv[sys.argv.index('--stability')+1])


def rows(path,sha=None):
    data=path.read_text()
    if sha:
        assert hashlib.sha256(data.encode()).hexdigest()==sha
    reader=csv.DictReader(data.splitlines())
    rec=namedtuple('Row',reader.fieldnames)
    return [rec(*(int(x) if x.isdigit() else x for x in r.values())) for r in reader]


def output(name,header,values):
    buf=io.StringIO()
    writer=csv.writer(buf,lineterminator='\n')
    writer.writerow(header.split())
    writer.writerows(values)
    file=HERE/(name+'.csv')
    if '--write' in sys.argv:
        file.write_text(buf.getvalue())
    assert file.read_text()==buf.getvalue()


def bits(n):
    return [i for i in range(n.bit_length()) if n>>i&1]


def show(items):
    return '|'.join(map(str,sorted(set(items))))


def triple(v):
    return v.a,v.e,v.D


def state(v):
    return v.H,v.a,v.E,v.D


original=rows(HERE.parent/'Open33.csv','e1d4fc7801f607425c3a0574641ab318367de184bb90b63eb4ace039a10e68d1')
pre=rows(HERE/'Pre.csv','130da7317be3180c5f24e56d53249dc69383401cfd4b78efebc7251221f7ad1d')
stab={(r.H,r.a,r.E):r.X_min for r in rows(STABILITY,'8215114d5d7cfbfb3674e271cec13a7da8449d55bb740b1e83e445ed9fee22eb')}
debt={triple(t) for t in rows(HERE/'Incidence25.csv') if t.outcome=='excluded'}
priced={triple(t) for t in rows(HERE/'Layer.csv') if t.outcome=='excluded'}
L=BeforeCompletion.losses()
integration=HERE.parents[1]/'integration'
if '--joint' in sys.argv:
    integration=Path(sys.argv[sys.argv.index('--joint')+1])


def joint(name,digest):
    raw=(integration/(name+'.csv.gz')).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==digest
    with gzip.open(io.BytesIO(raw),'rt') as file:
        for row in csv.DictReader(file):
            yield row,tuple(int(row[k]) for k in ('H','a','E','D','e','j'))


residual={key:(int(v['X']),int(v['Xmax'])) for v,key in joint('Residual',
    '6dc5296dd3033237c007e91a62212baef2a0a264a1d0ca675656d7237ca61dfb')}
better={(int(v['id']),key) for v,key in joint('Routes',
    '27b802ac55ab8e50a2d64f4a9e20654de45ce40fe808779a88487c4d95a37337')}
assert len(better)==7962


def direct(v):
    a,e,d=triple(v)
    if a==24:return 'Order24'
    if e==14:return 'No14'
    if a==25 and e>=20:return 'Order25'
    if e==24:return 'Restart'
    if e>=20 and d-e>=8:return 'Large'
    if (a,e,d) in debt:return 'Incidence25'
    if a==25:return 'Early25' if e==18 else 'Sixteen' if d<=23 else 'Last25'
    if (a,e,d) in priced:return 'Layer'
    return ''


@cache
def aa(a,e,u,klo,khi):
    return tuple(z for z in range(40) if klo<=5*a-e-u-2*z<=khi and
                 2*z+e<=(30,34,40,46,50,56,62,68,72,78)[a-25])


@cache
def choices(a,m,H,tmask,finalmask):
    return [v for (h,x,y),v in Promote.table(a,m).items() if h==H
            and (tmask>>x)&(finalmask>>y)&1]


@cache
def promote(a,m,H,tmask,finalmask,D,e,E):
    if m>=12:
        return 0
    options=choices(a,m,H,tmask,finalmask)
    if not options:
        return 1000
    credit=max(min(v[0],v[-1]+4*(D-e-m)) for v in options)
    return (29*1336-L[a,E,D]-522*a+29*(2*D-e-m)-534*33-credit+43)//44


@cache
def sides(a,E,e,m,d0,defects,X):
    possible=[]
    for key in groups[a,E,e,m]:
        H,D,u,mask=key
        if not mask & ((1<<defects.bit_length())-1):
            continue
        for v in groups[a,E,e,m][key]:
            if v.D>d0 or X>v.Xhi:continue
            z=aa(a,e,u,v.Klo,v.Khi)
            if z:possible.append((v,u,mask,z[0],z[-1]))
    return possible


def join(idx,v0,E):
    a,e0,d0=triple(v0)
    masks=v0.defect_mask
    hits=set()
    for u0 in bits(v0.slack_mask):
        m0=d0-e0-u0
        z0=aa(a,e0,u0,v0.K_min,v0.K_max)
        if not z0:continue
        for e in range(E,e0+1,2):
            i=(e0-e)//2
            for m in range(m0+1):
                c=m0-m
                if i==1 and not c:continue
                candidates=sides(a,E,e,m,d0,masks,v0.X_min)
                if not candidates:continue
                for p in range(i+1):
                    for q in range(c+1):
                        if i and (p+q==0 or p+q==i+c):continue
                        ds=d0-2*p-q
                        if ds<e+m:continue
                        # Bit z indexes one common original b_AA.
                        partner=0
                        current=[]
                        for v,u,mask,lo,hi in candidates:
                            gain=d0-v.D
                            for x,y,reverse in ((i-p,c-q,True),(p,q,False)):
                                if gain<2*x+y:continue
                                if 2*(2*x+y)>=2*i+c and (idx,v[:6]) not in better:continue
                                left=max(z0[0],lo-(gain-y)//2)
                                right=min(z0[-1],hi-x)
                                if left>right:continue
                                index=(2<<right)-(1<<left)
                                if reverse:
                                    partner|=index
                                else:
                                    current.append((index,v,mask))
                        for index,v,mask in current:
                            if not partner&index:continue
                            minimum=max(v.Xlo,v0.X_min,stab[v.H,a,E],
                                        promote(a,m,v.H,masks,mask,ds,e,E))
                            if minimum<=v.Xhi:
                                hits.add((v,m,m0,p,q,ds,minimum))
    return hits


if __name__=='__main__':
    assert len(original)==514 and len(pre)==12172 and len(set(map(state,pre)))==3978
    initial={triple(v):direct(v) for v in original}
    reason={state(v):'Order24' if v.a==24 else 'No14' if v.E==14 else
            'Restart' if v.E==24 else 'support25' if v.a==25 else 'records' for v in pre}
    groups=defaultdict(lambda:defaultdict(list))
    for v in pre:
        a,H,E,e,D=v.a,v.H,v.E,v.e,v.D
        r=67-H-a
        if a<26 or E<16 or e>22 or v.j!=1:continue
        if H==33 and initial.get(triple(v),'baseline'):continue
        if H==33 and (a!=34 or e!=18):continue
        if v[:6] not in residual:continue
        xmin,xmax=residual[v[:6]]
        v=v._replace(Xlo=max(v.Xlo,xmin),Xhi=min(v.Xhi,xmax))
        if H==33:v=v._replace(Xlo=max(v.Xlo,69+D))
        if v.Xhi<max(stab[H,a,E],v.Xlo):continue
        reason[state(v)]='crossings'
        for pair in v.pairs.split('|'):
            u,mask=map(int,pair.split('/'))
            m=D-e-u
            assert m>=0
            if H==33 and m:continue
            if (0<m<5 or (r>=1 and m<5) or (r>=2 and m<9) or
                (r>=3 and m<12) or (m==8 and r!=1)):continue
            if m<=11:
                maxW=18*a-2*D+e+2*m+2*(m>=9)+18*H+2*v.Xhi+10*r
                if maxW<v.Wmin:continue
            groups[a,E,e,m][H,D,u,mask].append(v)
    for data in groups.values():
        for bucket in data.values():
            for v in bucket:reason[state(v)]='transition'
    outcomes=[]
    routes=defaultdict(set)
    for idx,v0 in enumerate(original):
        result=initial[triple(v0)]
        links=set()
        if not result:
            for E in map(int,str(v0.E_values).split('|')):
                if E>=16:links.update(join(idx,v0,E))
            if not links:result='transition'
        for v,m,m0,p,q,ds,x in links:
            routes[v,m].add((idx,m0,p,q,ds,x))
            reason[state(v)]='open'
        outcomes.append((idx,*triple(v0),v0.X_min,result or 'open',
                         show(v.E for v,*_ in links),show(v.H for v,*_ in links),
                         show(z[1] for z in links),show(z[2] for z in links)))
    output('Original','id a e0 D0 X0_min outcome E H1 m m0',outcomes)
    output('States','H a E D outcome',((*key,z) for key,z in sorted(reason.items())))
    def records():
        for (v,m),entries in sorted(routes.items()):
            parents=set(z[0] for z in entries)
            yield (*state(v),v.e,m,v.H-33,min(z[5] for z in entries),v.Xhi,
                   len(parents),hex(sum(1<<i for i in parents)),
                   show(z[1] for z in entries),show(z[2] for z in entries),
                   show(z[3] for z in entries),show(z[4] for z in entries))
    output('Routes','H a E D e m promoted X_min X_max parents parent_bits m0 plus_AA plus_AO signed_D',records())
    alive=[z for z in outcomes if z[5]=='open']
    print('Original',Counter(z[5] for z in outcomes))
    print('Original by e',Counter(z[2] for z in alive),'min X',min(z[4] for z in alive))
    print('Reduced',Counter(reason.values()),'records with m',len(routes))
    print('Reduced by H',sorted(Counter(z[0] for z in reason if reason[z]=='open').items()))
    print('Reduced by m',sorted(Counter(m for v,m in routes).items()))
