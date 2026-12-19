"""Share actual crossing totals and mixed placements before projecting X."""
import gzip, sys
from pathlib import Path
from collections import defaultdict
from tempfile import TemporaryDirectory
from subprocess import run

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from Baseline import ROOT, KEY, index, write, project
import Wide
import A5
A2=ROOT/'inactive_recurrence/round5'
sys.path.insert(0,str(A2))
import Replay as P
from Placement import applies, bounds

FULL=KEY+' c u m S m5 m6 m7 AI AM II IM MM'
def bits(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1

def placement(out,base):
    groups=P.keyed(P.data('Next'))
    assert set(groups)==set(P.Next.scopes())
    live=defaultdict(int)
    for g,prices in groups.items():
        _,U,tests=P.price35((g,prices))
        if U<0:continue
        r,m,flag=g
        for k,V,_,_ in P.Next.slice35(g):
            assert V==(base[k]&((2<<(4*(35-m)))-1))
            for x in bits(V):
                for vals,choice in bounds(k,x,m):
                    if applies(vals,tests):
                        live[k+choice]|=1<<x
    by_m=project(live,lambda t:t[:6]+(t[8],))
    assert by_m==index(A2/'Next.csv',KEY+' m','retained_Xmask')
    by_cm=project(live,lambda t:t[:7]+(t[8],))
    assert all(k[1]>=26 for k in by_cm)
    write(out,'Placement.csv',KEY+' c m Xmask',((*k,v) for k,v in sorted(by_cm.items())))
    print('H35 placements, (c,m) and m projections',len(live),len(by_cm),len(by_m),flush=True)
    return live

def source():
    # Force shared variables before either dominance pass.
    src=Wide.prefix()
    def patch(old,new):
        nonlocal src
        assert src.count(old)==1,old
        src=src.replace(old,new)
    patch('map<Key,vector<Mix>> mixed;', '''int queryM, givenS, givenF, givenG, givenH, givenAI, givenL;
map<Key,vector<Mix>> mixed;''')
    patch('int h=m-f-g,T=5*f+6*g+7*h;', '''int h=m-f-g,T=5*f+6*g+7*h;
            if(givenS>=0 && (S!=givenS || f!=givenF || g!=givenG || h!=givenH))continue;''')
    patch('int outside=c-ai;', '''if(givenS>=0 && ai!=givenAI)continue;
                int outside=c-ai;''')
    patch('if(hi<lower)continue;', '''if(givenS>=0){
                    if(givenL>hi || (hi-givenL)%2)continue;
                    hi=givenL;
                }
                if(hi<lower)continue;''')
    patch('for(int m=0;m<=maxm;m++)for(Mix v:options(r,c,m)){',
          'for(int m=0;m<=maxm;m++)if(m==queryM)for(Mix v:options(r,c,m)){')
    original=(Wide.BASE/'Fibre.cpp').read_text()
    src+='    map<array<int,6>,Row> roster;\n'
    src+=original[original.index('    Row l;\n    while(input>>l.H)'):original.index('        if(l.H!=last)')]
    return src+r'''
        roster[{l.H,l.a,l.E,l.D,l.e,l.j}]=l;
    }
    assert(input.eof() && roster.size()==34091);
    array<int,6> k;
    int c,u,am,ii,im,mm;
    string bits;
    while(cin>>k[0]){
        for(int i=1;i<6;i++)cin>>k[i];
        cin>>c>>u>>queryM>>givenS>>givenF>>givenG>>givenH>>givenAI>>am>>ii>>im>>mm>>bits;
        assert(cin && u>=0 && u<63 && u+c==k[3]-k[4]);
        fixedM=queryM;
        givenL=am+im;
        if(givenS>=0){
            assert(c==givenAI+am && queryM==givenF+givenG+givenH);
            assert(givenS==givenAI+2*ii+im);
            assert(5*givenF+6*givenG+7*givenH==am+im+2*mm);
        }
        l=roster.at(k);
        l.um&=1LL<<u;
        mixed.clear();
        memo.clear();
        for(int x=int(bits.size())-1;x>=0;--x){
            Answer v{};
            bool yes=bits[bits.size()-1-x]=='1' && search(l,v,x);
            if(yes){
                assert(v.x==x && v.u==u && v.m==queryM);
                if(givenS>=0)assert(v.v.ai==givenAI && v.v.ii==ii && v.v.hi==im && v.v.hh==mm);
            }
            out<<int(yes);
        }
        out<<'\n';
    }
    assert(cin.eof() && out);
}
'''

def fixed(queries,out):
    with TemporaryDirectory(dir=out) as tmp:
        b=Path(tmp)
        raw=gzip.decompress((Wide.HERE/'Wide.dat.gz').read_bytes())
        assert Wide.sha(raw)==Wide.CACHE
        for name,v in zip(Wide.PARTS,raw.split(b'\0'),strict=True):
            (b/name).write_bytes(v)
        (b/'empty').touch()
        (b/'queries.cpp').write_text(source())
        run(['g++','-std=c++17','-O3',b/'queries.cpp','-o',b/'run'],check=True)
        with (b/'query').open('w') as f:
            for q,x in queries.items():
                print(*q,bin(x)[2:],file=f)
        with (b/'query').open() as f:
            run([b/n for n in ('run','newrules','prices','next','raw','trueE','empty',
                    'unused','rates','partner.lines','prices.hall','empty','pts')],stdin=f,check=True)
        with (b/'raw').open() as f:
            return {q:int(row,2) for q,row in zip(queries,f,strict=True)}

def main(out):
    base={k:v for k,v in index(HERE.parent/'Records.csv.gz',KEY,'retained_Xmask').items() if v}
    live=placement(out,base)
    keys=set()
    for k,x in base.items():
        H,a,E,D,e,j=k
        if a>=26 and D-e<=11 and 0<=67-H-a<=2:
            keys.add(k)
            for c,m in A5.branches(67-H-a,D-e):
                live[k+(c,D-e-c,m)+(-1,)*9]=x
    print('Small-cut keys, overall queries',len(keys),len(live),flush=True)
    live=dict(sorted(live.items()))
    tests=fixed(live,out)
    assert all(not v&~live[t] for t,v in tests.items())
    assert project({t:z for t,z in tests.items() if t[9]<0},lambda t:t[:6])=={k:base[k] for k in keys}
    result=[]
    for t,x in live.items():
        y=tests[t]
        z=sum(1<<v for v in bits(y) if A5.allows(t[:6],v,t[6],t[8]))
        result.append((*t,x,y,z))
    write(out,'Refinements.csv.gz',FULL+' input_Xmask fixed_Xmask retained_Xmask',result)
    print('Original, common, contact branch bits',*[sum(t[i].bit_count() for t in result) for i in (-3,-2,-1)])

if __name__=='__main__':
    main(Path(sys.argv[1]).resolve())
