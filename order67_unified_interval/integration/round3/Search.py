"""Reprice the full Terminal search, then query exact signed fibres."""
import csv
import gzip
import hashlib
import subprocess
import sys
from pathlib import Path
from collections import defaultdict, namedtuple

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
ROOT = BASE.parent
TRANS = ROOT/'simultaneous_selection'/'transition'
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(ROOT/'hall'))
import Order67HallStreams as hall
import Catalogue

if not __debug__:
    raise SystemExit('Enable assertions')


def read(file):
    with (gzip.open if file.suffix == '.gz' else open)(file, 'rt', newline='') as src:
        reader = csv.reader(src)
        Row = namedtuple('Row', next(reader))
        for line in reader:
            yield Row(*(int(x) if x.lstrip('-').isdigit() else x for x in line))


def bounds():
    for v in hall.base + hall.fine:
        zero = int(v in hall.fine)
        t,s,rhs,beta = hall.run(v, zero)
        yield v[0],t,0 if zero else beta,s,0,rhs,zero


def accepts(lines,a,e,u,b,c):
    return all(t*e + beta*b + s*u + g*c <= rhs
               for d,t,beta,s,g,rhs,zero in lines if d==a and (not zero or b==0))


def prepare(work):
    # Terminal.py produces this deterministic specialisation of Fibre.cpp.
    src = (work/'terminal.cpp').read_text()
    def patch(old, new):
        nonlocal src
        assert src.count(old)==1, old
        src=src.replace(old, new)
    patch('bool search(Row', (HERE/'Hall.inc').read_text()+'\nbool search(Row')
    patch('assert(argc==10);', 'assert(argc==13); loadHall(argv[10],argv[11],argv[12]); argc-=3;')
    patch('if(fail || aa>aahi)continue;', '''if(fail || aa>aahi)continue;
        if(fixedAA>=0){aa=max(aa,fixedAA); aahi=min(aahi,fixedAA);}
        unsigned long long allow=0;
        for(int b=aa;b<=aahi;b++){
            assert(b<64);
            if(hallOK(a,e,b,u,c))allow|=1ULL<<b;
        }
        if(!allow)continue;''')
    patch('for(auto &mix0:mix){','''for(auto &mix0:mix){
            if(fixedM>=0 && mix0.m!=fixedM)continue;''')
    patch('if(advanced && H==42){','''if(!(allow>>b&1))continue;
                                if(advanced && H==42){''')
    # H=33 already discharged by Omission. Keep every other input record.
    patch('Answer v{};', '''if(l.H==33)continue;
        for(auto [u,t,b,m,lo,hi]:queries[{l.H,l.a,l.E,l.D,l.e,l.j}]){
            Row z=l;
            assert((z.um>>u&1) && (z.tm>>t&1) && lo<=hi && hi-lo<63);
            z.um=1LL<<u; z.tm=1LL<<t;
            fixedM=m; fixedAA=b;
            I mask=0;
            for(int x=lo;x<=hi;++x){
                Answer y{};
                if(!search(z,y,x))continue;
                assert(y.x==x && y.u==u && y.m==m && y.aa==b && y.t==t);
                mask|=1LL<<(x-lo);
            }
            for(int i:{l.H,l.a,l.E,l.D,l.e,l.j,u,t,b,m,lo})point<<i<<',';
            point<<mask<<'\\n';
        }
        fixedM=fixedAA=-1;
        Answer v{};''')
    start = src.index('        if(argc==9 && l.prior){')
    stop = src.index('        int near=0;', start)
    src = src[:start]+src[stop:]
    (work/'hall.cpp').write_text(src)
    subprocess.run(['g++','-O3','-Wall','-Wextra','-std=c++17',work/'hall.cpp',
                    '-o',work/'hall'],check=True)


def counts(rows):
    return len({k[:4] for k in rows}),len({k[:3] for k in rows}),len(rows)


def baseline():
    old = {v[:6]:v for v in read(BASE/'Latest.csv.gz')}
    assert len(old)==40846
    # The even maximum follows from the prices, including the aa=0 guard.
    lines=list(bounds())
    caps={a:max(e for e in range(0,80,2) for b in range(40)
                if accepts(lines,a,e,0,b,0)) for a in range(25,30)}
    assert caps=={25:28,26:32,27:38,28:42,29:48}
    keep={k:v for k,v in old.items() if v.e<=caps.get(v.a,999)}
    assert counts(keep)==(6551,390,39502)
    orig={p.id:p for p in read(TRANS/'Original5.csv') if p.outcome=='open'}
    assert len(orig)==119
    paths=[p for p in read(BASE/'Transport.csv.gz') if p.id in orig]
    seen=set()
    keys=set()
    tight=defaultdict(int)
    want=set()
    for p in paths:
        assert orig[p.id].a==p.a
        seen.add(p.id)
        keys.add(p[1:5])
        gap=[]
        for H,D,x in [(p.H,p.D,p.minX),(p.reverseH,p.reverseD,p.reverseMinX)]:
            key=H,p.a,p.E,D,p.e,1
            assert key in keep and keep[key].X<=x<=keep[key].Xmax
            r=67-H-p.a
            gap.append(2*(x-p.E)-7*r)
            want.add((*key,D-p.e-p.c,p.support-r))
        assert min(gap)>=124
        if sum(gap)==248:
            tight[p.H,p.reverseH,p.a,p.E,p.support]+=1
    assert seen==set(orig) and (len(keys),len(paths))==(187,135929)
    assert tight=={(40,40,27,18,0):85,(37,37,28,16,2):1}
    print('Independent baseline',counts(keep),len(orig),len(keys),len(paths),dict(tight))
    return old,keep,paths,want


def queries(work,want,old):
    import BridgeJoin
    pre={v[:6]:v for v in BridgeJoin.B.pre}
    with (work/'queries').open('w') as out:
        for key in sorted(want):
            v=pre[key[:6]]
            u,m=key[-2:]
            z=old[key[:6]]
            tm=dict(tuple(map(int,p.split('/'))) for p in v.pairs.split('|'))[u]
            for t in BridgeJoin.B.bits(tm):
                for b in BridgeJoin.B.aa(v.a,v.e,u,v.Klo,v.Khi):
                    print(*v[:6],u,t,b,m,z.X,z.Xmax,file=out)


def run(work,stage,lines,query=False):
    with (work/'prices.hall').open('w') as out:
        for line in lines:
            assert len(line)==7 and max(map(abs,line))<10**14
            print(*line,file=out)
    subprocess.run([work/p for p in ('hall','newrules','prices','next',
                    stage+'.raw','trueE','origins','unused','rates','partner.lines',
                    'prices.hall','queries' if query else 'empty',stage+'.points')],check=True)
    data={}
    for v in read(work/(stage+'.raw')):
        assert v[:6] not in data
        c=v.D-v.e-v.u
        assert accepts(lines,v.a,v.e,v.u,v.aa,c)
        data[v[:6]]=v
    first=next(iter(data.values()))
    Catalogue.save(work,stage+'.csv',' '.join(first._fields)+' r T c i K W Q loss',
                   (tuple(v)+Catalogue.check(v) for v in data.values()))
    print(stage,counts(data),flush=True)
    return data


def main(work):
    assert hashlib.sha256((work/'partner.lines').read_bytes()).hexdigest()==(
        '744a119abc2b89432b0a9c7f87c8f05f29096886f3fdd6273102651ed680809f')
    old,_,_,want=baseline()
    prepare(work)
    (work/'empty').write_bytes(b'')
    queries(work,want,old)
    lines=list(bounds())
    run(work,'Hall',lines)
    from CrossingHall import cuts
    run(work,'Joint',lines+cuts(),True)


if __name__=='__main__':
    main(Path(sys.argv[1]).resolve())
