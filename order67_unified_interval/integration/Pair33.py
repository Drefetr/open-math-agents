"""Project both complementary signs at original H=33. See Pair33.md."""
import csv
import gzip
import io
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

BASE = Path(__file__).resolve().parent
SOURCE = BASE.parent / 'simultaneous_selection'
NEW = SOURCE / 'transition'


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def expand(folder):
    # Compile a temporary specialization. Same integer test, with u and m
    # fixed before each query. Do not impose the favourable sign on both sides.
    code = (BASE/'Fibre.cpp').read_text()
    assert code.count('int target=0,bool highest=false') == 1
    code = code.replace('int target=0,bool highest=false',
                        'int target=0,bool highest=false,int fix=-1')
    assert code.count('for(auto &mix0:mix){') == 1
    code = code.replace('for(auto &mix0:mix){',
                        'for(auto &mix0:mix){ if(fix>=0 && mix0.m!=fix)continue;')
    code = code.replace('if(argc==9 && l.prior){','if(argc==9 && l.a>=26){')
    code = code.replace('id,H,a,E,D,e,j,X,u,t,c0','id,H,a,E,D,e,j,X,u,t,m')
    start = code.index('                auto allowed=')
    stop = code.index('            }\n        }\n        int near=', start)
    code = code[:start]+r"""
                int maxc=o.D-o.e-first(o.um);
                for(I bs=z.um;bs;bs&=bs-1){
                    int u=first(bs),c=z.D-z.e-u;
                    if(c>maxc || c<0)continue;
                    z.um=1LL<<u;
                    int r=67-z.H-z.a;
                    int last=c<=8?(c>0):c<=11?2:67;
                    for(int m=0;m<=min(last-r,z.mmax);++m){
                        Answer y{};
                        if(!search(z,y,0,false,m))continue;
                        assert(y.m==m && y.u==u);
                        for(int k:{o.id,z.H,z.a,z.E,z.D,z.e,z.j,y.x,y.u,y.t})routes<<k<<',';
                        routes<<m<<'\n';
                    }
                }
""" + code[stop:]
    (folder/'pair.cpp').write_text(code)
    subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',folder/'pair.cpp',
                    '-o',folder/'pair'],check=True)
    subprocess.run([folder/name for name in ('pair','newrules','prices','next',
                    'repeated.csv','trueE','origins','signs.csv','rates')],check=True)
    assert (folder/'repeated.csv').read_bytes() == (folder/'retained.csv').read_bytes()



def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def save(name,header,records,write):
    stream=io.StringIO()
    out=csv.writer(stream,lineterminator='\n')
    out.writerow(header.split())
    out.writerows(records)
    data=stream.getvalue().encode()
    path=BASE/name
    zipped=name.endswith('.gz')
    if write:
        path.write_bytes(gzip.compress(data,mtime=0) if zipped else data)
    assert (gzip.decompress(path.read_bytes()) if zipped else path.read_bytes())==data


def population():
    allowed={tuple(int(t[k]) for k in 'n d8 d9 d10 d11 d12'.split())
             for t in rows(NEW/'Population16.csv') if t['status']=='open'}
    assert len(allowed)==145
    count=Counter()
    with gzip.open(BASE/'Residual.csv.gz','rt') as f:
        for v in csv.DictReader(f):
            if v['E']=='16':
                assert v['n13']=='0'
                key=tuple(int(v[k]) for k in 'a n8 n9 n10 n11 n12'.split())
                assert key in allowed
                count[key]+=1
    assert len(count)==7 and sum(count.values())==6491
    print('Population16 compatible records',sum(count.values()))


def project(folder,write):
    baseline=rows(BASE/'OriginalRoutes.csv')
    origins=rows(SOURCE/'Open33.csv')
    tests=rows(NEW/'Selection.csv')
    assert len(baseline)==len(tests)==len(origins)==514
    status=[]
    for i,(b,s,o) in enumerate(zip(baseline,tests,origins)):
        assert int(b['id'])==i
        assert (b['a'],b['e0'],b['D0'])==tuple(s[k] for k in 'aeD')==tuple(o[k] for k in 'aeD')
        status.append(s['exclusion'] if b['status']=='open' else b['status'])
    assert [status.count(k) for k in ('Early25','Sixteen','Last25','open')]==[8,8,2,291]

    # A separate route-independent proof that at most two inactive lows remain.
    exceptions=set()
    for i,o in enumerate(origins):
        if status[i]!='open':
            continue
        a,e0,d0=map(int,(o['a'],o['e'],o['D']))
        assert a>=26
        for u0 in bits(int(o['slack_mask'])):
            c0=d0-e0-u0
            assert 0<=c0<=12
            if c0>=12:
                exceptions.add((a,e0,d0))
    assert exceptions=={(31,16,28),(34,18,30)}

    # For each side retain all possible values of the ORIGINAL crossing
    # count. An opposite sign matches the common retained marked graph.
    options=defaultdict(list)
    for row in rows(folder/'signs.csv'):
        i,H,a,E,D,e,j,x,u,t,m=map(int,row.values())
        o=origins[i]
        assert status[i]=='open' and int(o['a'])==a and j==1
        e0,d0=int(o['e']),int(o['D'])
        assert E<=e<=e0 and D<=d0 and str(E) in o['E_values'].split('|')
        assert x>=int(o['X_min']) and t<int(o['defect_mask']).bit_length()
        r=67-H-a
        c=D-e-u
        assert min(u,c,t,r,m)>=0
        for u0 in bits(int(o['slack_mask'])):
            c0=d0-e0-u0
            if c<=c0:
                key=i,E,e,c,c0,r+m
                options[key].append((H,a,E,D,e,j,x,u,t,m))
    output=[]
    any_side=defaultdict(list)
    better=defaultdict(list)
    missing=0
    bounds={}
    for key,group in sorted(options.items()):
        i,E,e,c,c0,n=key
        o=origins[i]
        d0,e0=int(o['D']),int(o['e'])
        budget=2*d0-(e0-e)-(c0-c)
        least=min(v[3] for v in group)
        for v in sorted(group):
            H,a,E,D,e,j,x,u,t,m=v
            if D+least>budget:
                missing+=1
                continue
            r=67-H-a
            assert a>=26 and r<=2 and H<=41 and x>=79+3*r+m+2*(n==3)
            bounds[n,r]=min(bounds.get((n,r),999),x)
            if n>2:
                assert (a,E,e0,d0,e,c0,c,n)==(31,16,16,28,16,12,12,3)
                assert x>=84
            if r==2:
                assert E<=e<=e0<=18 and c>=9
            good=2*D<=budget
            output.append((i,*v,c,c0,n,least,budget,int(good)))
            any_side[i].append(v)
            if good:
                better[i].append(v)
    assert sorted(any_side)==sorted(better)==[i for i in range(514) if status[i]=='open']
    assert missing==0 and len(output)==48234
    assert bounds=={(n,r):79+n+2*r+2*(n==3) for n in range(4) for r in range(min(n,2)+1)}
    print('Support and inactive floors',sorted(bounds.items()))
    print('Rejected by opposite-side budget',missing,'retained',len(output))
    save('Pairs33.csv.gz','id H a E D e j X u t m c c0 support opposite_min_D budget favourable',output,write)

    # Recover exactly the old favourable-sign route keys and minima, after
    # excluding a=25, without using its predecessor flag in the new search.
    prev={}
    with gzip.open(BASE/'Routes.csv.gz','rt') as f:
        for line in csv.DictReader(f):
            i,H,a,E,D,e,j,x,u,t,c0=map(int,line.values())
            if a>=26:
                prev[i,H,a,E,D,e,j]=x
    def floors(byid):
        answer={}
        for i,g in byid.items():
            for v in g:
                key=(i,*v[:6])
                answer[key]=min(answer.get(key,999),v[6])
        return answer
    assert floors(better)==prev and len(prev)==7754
    assert {k[1:5] for k in floors(any_side)}=={k[1:5] for k in prev}

    def counts(data):
        return [len({v[1:k] for v in data}) for k in (5,4,7)]+[
            len(data),len({v[0] for v in data}),min(data.values(),default='')]
    def pipe(vals):
        return '|'.join(map(str,sorted(set(vals))))
    def summary(i):
        group=any_side.get(i,[])
        return (i,baseline[i]['a'],baseline[i]['e0'],baseline[i]['D0'],status[i],
                pipe(v[2] for v in group),pipe(v[0] for v in group),
                pipe(67-v[0]-v[1]+v[9] for v in group),
                min((v[6] for v in group),default=''))
    save('Origins33.csv','id a e0 D0 status possibleE possibleH support minX',
         (summary(i) for i in range(514)),write)
    results=[]
    for view,byid in [('any',any_side),('favourable',better)]:
        data=floors(byid)
        line=(view,'all',*counts(data))
        print(*line)
        results.append(line)
        for label,values,func in [('H',range(33,44),lambda k:k[1]),
                                  ('a',range(24,35),lambda k:k[2]),
                                  ('r',range(3),lambda k:67-k[1]-k[2]),
                                  ('E',range(16,23,2),lambda k:k[3])]:
            for value in values:
                results.append((view,label+str(value),*counts(
                    {k:x for k,x in data.items() if func(k)==value})))
    save('Successors33.csv','view stratum states groups records routes origins minX',results,write)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    work=Path(sys.argv[1]).resolve()
    subprocess.run(['sha256sum','--quiet','-c',BASE/'Layer.sha256'],cwd=work,check=True)
    population()
    expand(work)
    project(work,'--write' in sys.argv)
