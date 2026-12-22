"""Join the 111-edge ceiling and histogram prices to the v2 search."""
import hashlib
import subprocess
import sys
from pathlib import Path
from collections import defaultdict

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from Search import BASE, ROOT, read, bounds, counts, run, Catalogue
from CrossingHall import cuts

PURE = ROOT/'pure_neighbourhoods'/'round3'

CRIT=ROOT/'critical_transfer'/'round3'
INACTIVE=ROOT/'inactive_recurrence'/'round3'
ACTIVE=ROOT/'active_contacts'/'round3'
FLOORS=[(7,11,15,18),(6,11,14,18),(5,10,14,17)]


def histograms(work):
    # Reuse both independent recurrences with the strengthened floors.
    cpp=(PURE/'Contact.cpp').read_text().split('int main()')[0]
    checks=(PURE/'CheckContact.py').read_text().split('def replay()')[0]
    for b,F in enumerate(FLOORS):
        src=cpp[:cpp.index('        need[5]-=bare;')]+''.join(
            f'        need[{i}]={v};\n' for i,v in enumerate(F,5))+cpp[cpp.index('        for(int v=0;v<=3;v++)'):]
        src+='''
int main() {
    Search s(0);
    const int b=BARE;
    for(int n=0;n<=(b<=1?22:27);++n)
    for(int a=0;a<=n;++a) for(int d=0;d<=n-a;++d) {
        int c=n-a-d;
        if(!s.possible({a,d,c,0})) continue;
        for(int t=0;t<=42-n;++t){
            int f=42-n-t;
            if(d+2*c+3*t+4*f>109-2*b) continue;
            if(!b && 3*t>25*(27-n)) continue;
            if(s.possible({a,d,c,t})) cout<<a<<" "<<d<<" "<<c<<" "<<t<<" "<<f<<"\\n";
        }
    }
}
'''.replace('BARE',str(b))
        (work/'price.cpp').write_text(src)
        subprocess.run(['g++','-O3','-std=c++17',work/'price.cpp','-o',work/'price'],check=True)
        lines=subprocess.check_output([work/'price'],text=True).splitlines()
        found=set(tuple(map(int,x.split())) for x in lines)
        cap=tuple(3*i-v for i,v in enumerate((0,0,0,0,0,*F)))
        assert checks.count('(0, 3, 6, 9, 12, 8+B, 7, 7+B, 6)')==1
        (work/'score.py').write_text(checks.replace('(0, 3, 6, 9, 12, 8+B, 7, 7+B, 6)',str(cap)))
        import runpy
        possible=runpy.run_path(str(work/'score.py'))['recurrence'](b)
        expected=set()
        # Clipped score 126-K = 3*a+2*d+c-f. No q=0,1 cap is used.
        top=22 if b<2 else 27
        for a in range(top+1):
            for d in range(top+1-a):
                for c in range(top+1-a-d):
                    n=a+d+c
                    score=3*a+2*d+c
                    if score<17+2*b or not possible((0,c,d,a)):continue
                    for f in range(min(42-n,score-17-2*b)+1):
                        t=42-n-f
                        if not b and 3*t>25*(27-n):continue
                        if possible((t,c,d,a)):expected.add((a,d,c,t,f))
        assert found==expected
        print('Histograms',b,len(found),flush=True)
        for h in sorted(found): yield b,h


def prefixes(work):
    data={}
    impossible={v[:5] for v in read(CRIT/'Two.csv')}
    assert len(impossible)==4
    found=set()
    for b,(a,d,c,t,f) in histograms(work):
        if b==2 and (a,d,c,t,f) in impossible:
            found.add((a,d,c,t,f))
            continue
        q=[0]*a+[1]*d+[2]*c+[3]*t+[4]*f
        assert len(q)==42
        lo=sum(q)
        for K in range(lo,110-2*b if f else lo+1):
            if b<2 and K<100-2*b:continue
            N=t+f
            J=K-lo+f
            costs=[sum(q[:i]) for i in range(42)]+[K]
            for e in range(16,23,2):
                u=125-e-2*b-K
                if u<0:continue
                if 660*(e+2*b)+450*u+60*a+78*N+72*J>19770+120*b:continue
                key=b,e,K
                if key not in data:data[key]=costs
                else:data[key]=list(map(min,data[key],costs))
    assert found==impossible
    assert all(K>=102-2*b for b,e,K in data if b<=1)
    print('Ranges',[(b,e,min((K for B,E,K in data if (B,E)==(b,e)),default=None))
                    for b in range(3) for e in range(16,23,2)],flush=True)
    Catalogue.save(work,'Bounds.csv','b e K '+' '.join('L'+str(i) for i in range(43)),
                   ((*k,*data[k]) for k in sorted(data)))
    return data


def weighted(work):
    subprocess.run(['g++','-std=c++17','-O3',ACTIVE/'Weighted.cpp','-o',work/'weighted'],check=True)
    profiles=set()
    for b,low in enumerate([104,102,98]):
        with subprocess.Popen([work/'weighted',str(b),str(109-2*b)],stdout=subprocess.PIPE,text=True) as p:
            for line in p.stdout:
                if line.startswith('H '):
                    K,*v=map(int,line.split()[1:])
                    assert K==sum(i*n for i,n in enumerate(v)) and sum(v)==42
                    profiles.add((b,*v))
            assert p.wait()==0
        assert min(sum(i*n for i,n in enumerate(v)) for B,*v in profiles if B==b)==low
    print('Weighted histograms',len(profiles),flush=True)
    return profiles


def diameter(work,prior):
    # Diameter and minimum degree six apply to the complete reduced host.
    subprocess.run(['g++','-O3','-std=c++17',INACTIVE/'Recurrence.cpp','-o',work/'recurrence'],check=True)
    with (work/'diameter.csv').open('w') as out:
        subprocess.run([work/'recurrence'],check=True,stdout=out)
    data={}
    impossible={v[:5] for v in read(CRIT/'Two.csv')}
    rows=list(read(work/'diameter.csv'))
    assert len(rows)==len(set(rows))==16655
    profiles=weighted(work)
    for b,K,a,d,c,t,f in rows:
        if b<=2 and (b,a,d,c,t,f) not in profiles:continue
        if b==2 and (a,d,c,t,f) in impossible:continue
        if b==0 and 3*t>25*(27-a-d-c):continue
        q=[0]*a+[1]*d+[2]*c+[3]*t+[4]*f
        assert len(q)==42 and sum(q)<=K<=sum(q)+9*f
        J=K-sum(q)+f
        costs=[sum(q[:i]) for i in range(42)]+[K]
        for e in range(16,23,2):
            u=125-e-2*b-K
            if u<0 or 660*(e+2*b)+450*u+60*a+78*(t+f)+72*J>19770+120*b:continue
            key=b,e,K
            if b<=2:assert all(x>=y for x,y in zip(costs,prior[key]))
            if key not in data:data[key]=costs
            else:data[key]=list(map(min,data[key],costs))
    assert all(K >= (104,101,98,89)[b] for b,e,K in data)
    print('Diameter',[(b,min((K for B,E,K in data if B==b and E==22),default=None)) for b in range(4)],flush=True)
    Catalogue.save(work,'Diameter.csv','b e K '+' '.join('L'+str(i) for i in range(43)),
                   ((*k,*data[k]) for k in sorted(data)))
    return data


def masks(work):
    rows=list(read(INACTIVE/'Residual.csv.gz'))
    assert len(rows)==len(set(v[:8] for v in rows))==24454
    assert sum(v.Xmask.bit_count() for v in rows)==474302
    limits={v[:10]:(v.lower,v.upper) for v in read(ACTIVE/'Supports.csv') if v.keep}
    assert len(limits)==3986
    result={}
    for v in rows:
        key=(42,25,v.E,v.D,v.e,1,v.aa,v.u,v.D-v.e-v.u,v.m5+v.m6+v.m7)
        if key not in limits:continue
        lo,hi=limits[key]
        bits=v.Xmask & ((1<<(hi+1))-(1<<lo))
        if bits:result[v[:8]]=bits
    print('After supports',len(result),sum(m.bit_count() for m in result.values()),flush=True)
    with (work/'allowed42').open('w') as f:
        for v in rows:
            assert v.Xmin>=77 and v.Xmax<=168 and v.Xmask.bit_length()==v.Xmax+1
            if v[:8] in result:print(*v[:8],format(result[v[:8]],'0169b'),file=f)
    return result


def extend(work,table):
    # Start with the same generated v1 C++ file. Reuse only unaffected supports.
    src=(work/'hall.cpp').read_text()
    def replace(old,new):
        nonlocal src
        assert src.count(old)==1
        src=src.replace(old,new)
    replace('bool search(Row', '''#include <bitset>
map<array<int,7>,array<unsigned,169>> mix42;
int L[4][23][110][43];
bool search(Row''')
    # At a=25, r=0 is precisely the 42-high case. Its masks depend on
    # each mixed degree count separately, so neither dominance rule applies.
    replace('if(any_of(front.', 'if(r && any_of(front.')
    replace('front.erase(remove_if(', 'if(r)front.erase(remove_if(')
    replace('if(any_of(all.', 'if(r && any_of(all.')
    replace('            if(charge[m]<0){','''            const unsigned *bits42=nullptr;
            if(H==42){
                auto v=mix0.v;
                auto it=mix42.find({E,e,D,u,v.f,v.g,v.h});
                if(it==mix42.end())continue;
                bits42=it->second.data();
                if(target && !(bits42[target]&allow))continue;
            }
            if(charge[m]<0){''')
    replace('x+=highest?-1:1){','''x+=highest?-1:1){
                    if(bits42 && !(bits42[x]&allow))continue;''')
    replace('if(!(allow>>b&1))continue;','''if(!(allow>>b&1))continue;
                                if(bits42 && !(bits42[x]>>b&1))continue;''')
    replace('assert(argc==13);','''assert(argc==13);
    ifstream hist(string(argv[4])+".in");
    ofstream exact(string(argv[4])+".out");
    int pE,pe,pD,bare,slack,pf,pg,ph,loaded=0;
    bitset<169> bm;
    while(hist>>pE>>pe>>pD>>bare>>slack>>pf>>pg>>ph>>bm){
        assert(bare>=0 && bare<32);
        auto &bits=mix42[{pE,pe,pD,slack,pf,pg,ph}];
        for(int x=77;x<=168;x++)if(bm[x])bits[x]|=1U<<bare;
        ++loaded;
    }
    assert(hist.eof() && loaded>0 && exact);''')
    replace('assert(possible && upper.x>=v.x);','''assert(possible && upper.x>=v.x);
        if(l.H==42){
            bitset<169> mask;
            for(int x=77;x<=l.X;x++){
                Answer check{};
                if(search(l,check,x))mask.set(x);
            }
            exact<<l.E<<" "<<l.e<<" "<<l.D<<" "<<mask<<endl;
        }''')
    code='void initL(){\n'
    for (b,e,k),line in table.items():
        code+=''.join(f'L[{b}][{e}][{k}][{i}]={v};' for i,v in enumerate(line))+'\n'
    replace('int main(int argc,char**argv){',code+'}\nint main(int argc,char**argv){initL();')
    replace('if(l.H==33)continue;', 'if(l.H==33 || l.a!=25)continue;')
    replace('if(!allow)continue;', 'if(!allow || e>22)continue;')
    replace('if(floor<=min(end,5*a-D-2*b)', '''int maxRich=min(end,5*a-D-2*b);
                                if(b<=3){
                                    int K=125-e-u-2*b, support=r+m;
                                    assert(16<=e && K>=0);
                                    assert(K<=109-2*b && 42-support>=P);
                                    const auto *lower=L[b][e][K];
                                    if(!lower[42])continue;
                                    if(c+lower[42-support]>K)continue;
                                    floor=max(floor,lower[P]);
                                    maxRich=min({maxRich,K-lower[42-P],K-c-lower[42-P-support]});
                                }
                                if(floor<=maxRich''')
    (work/'contact.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-O3',work/'contact.cpp','-o',work/'hall'],check=True)


def project(work,table,masks42):
    old={v[:6]:v for v in read(HERE.parent/'v2'/'Joint2.csv.gz')}
    lite={k:v for k,v in old.items() if v.a!=25 or v.e<=22}
    assert counts(old)==(6245,377,36890)
    new={k:v for k,v in lite.items() if v.a!=25}
    for v in read(work/'Contact.csv'):
        assert v.a==25 and v.e<=22 and v[:6] not in new
        if v.aa<=3:
            L=table[v.aa,v.e,v.K]
            n=v.m+v.r
            assert v.c+L[42-n]<=v.K
            assert L[v.P]<=v.rich<=v.K-max(L[42-v.P],v.c+L[42-v.P-n])
        if v.H==42:
            key=v.E,v.e,v.D,v.aa,v.u,v.m5,v.m6,v.m7
            assert (masks42[key]>>v.X)&1
        new[v[:6]]=v
    print('After cap only',counts(lite),'after contact join',counts(new))
    for k,v in new.items():
        assert v[:6] in lite and v.X>=old[k].X and v.Xmax<=old[k].Xmax and not v.near & ~old[k].near
    print('Changed representatives',sum(v!=old[k] for k,v in new.items()),
          'minima up',sum(v.X>old[k].X for k,v in new.items()),
          'maxima down',sum(v.Xmax<old[k].Xmax for k,v in new.items()))
    contacts=new
    assert counts(contacts)==(6076,370,36089)
    new={k:v for k,v in contacts.items() if (v.a,v.E)!=(31,16)}
    save=Catalogue.save
    save(work,'Joint3.csv',' '.join(next(iter(old.values()))._fields),(new[k] for k in old if k in new))
    save(work,'Excluded.csv','H a E D e j reason',
         ((*k,'stars' if k in contacts else 'contact' if k in lite else 'cap') for k in old if k not in new))
    def summary():
        for name,rows in [('v2',old),('cap25',lite),('contacts',contacts),('joint',new)]:
            for h in ['all',*range(34,43)]:
                vs=[v for v in rows.values() if h=='all' or v.H==h]
                line=(name,h,*counts(vs),min(v.X for v in vs),max(v.Xmax for v in vs),
                      max(v.E for v in vs),min(v.X-v.E for v in vs))
                if name=='joint': print(*line)
                yield line
    save(work,'Counts3.csv','stage H states groups records Xmin Xmax Emax min_X_minus_E',summary())
    groups=defaultdict(list)
    for v in new.values():groups[v[:3]].append(v)
    save(work,'Groups3.csv','H a E states records Xmin Xmax emax Dmax',
         ((*k,counts(vs)[0],len(vs),min(v.X for v in vs),max(v.Xmax for v in vs),
           max(v.e for v in vs),max(v.D for v in vs)) for k,vs in sorted(groups.items())))
    excluded=set(read(CRIT/'Removed.csv'))
    assert set(lite)==set(old)-excluded
    assert counts([v for v in read(HERE.parent/'v1'/'Joint.csv.gz') if v[:6] not in excluded])==(6200,370,36398)
    at42=[v for v in new.values() if v.H==42]

    assert all(v.X>=v.E+63 for v in at42)
    projected={}
    for (E,e,D,*_),mask in masks42.items():
        projected[E,e,D]=projected.get((E,e,D),0)|mask
    exact={}
    for line in (work/'Contact.raw.out').read_text().splitlines():
        E,e,D,bits=line.split()
        key=int(E),int(e),int(D)
        assert key not in exact
        exact[key]=int(bits,2)
    assert set(exact)=={(v.E,v.e,v.D) for v in at42}
    for v in at42:
        key=v.E,v.e,v.D
        mask=exact[key]
        assert not mask & ~projected[key]
        assert (mask & -mask).bit_length()-1==v.X and mask.bit_length()-1==v.Xmax
        assert (mask>>67)&16383==v.near
    save(work,'Exact42.csv','E e D Xmask',((*k,exact[k]) for k in sorted(exact)))
    assert counts(new)==(6011,367,35723) and counts(at42)==(122,4,256)
    print('X at 42',len(exact),sum(v.bit_count() for v in exact.values()),
          'was',len(projected),sum(v.bit_count() for v in projected.values()))
    survivors={v[1:] for v in read(CRIT/'Survivors.csv')}
    assert len(survivors)==259
    for v in new.values():
        if v.a!=25:continue
        assert not v.n13 and (v.E,v.n8,v.n9,v.n10,v.n11,v.n12) in survivors
        if v.e==22:assert v.u<=1 and 2<=v.aa<=4
    print('42 tight',counts([v for v in at42 if v.X==v.E+63]))
    assert counts([v for v in new.values() if v.X==77])==(35,15,92)
    assert all(p.a>25 for p in read(HERE.parent/'v1'/'Signs.csv.gz'))


if __name__=='__main__':
    work=Path(sys.argv[1]).resolve()
    assert hashlib.sha256((work/'hall.cpp').read_bytes()).hexdigest()=='023d990f1252675012360798bc1b42ce5e50cc0d9d2cffba7e78c7e30d5f584e'
    assert hashlib.sha256((work/'partner.lines').read_bytes()).hexdigest()=='744a119abc2b89432b0a9c7f87c8f05f29096886f3fdd6273102651ed680809f'
    subprocess.run(['sha256sum','--quiet','-c',BASE/'Layer.sha256'],cwd=work,check=True)
    # Keep the generated v1 executable and every original layer intact.
    parent=work
    work=parent/'transfer'
    work.mkdir(exist_ok=True)
    import shutil
    for name in 'hall.cpp newrules prices next trueE origins rates partner.lines'.split():
        shutil.copyfile(parent/name,work/name)
    (work/'empty').write_bytes(b'')
    table=diameter(work,prefixes(work))
    masks42=masks(work)
    shutil.copyfile(work/'allowed42',work/'Contact.raw.in')
    extend(work,table)
    run(work,'Contact',list(bounds())+cuts())
    project(work,table,masks42)
