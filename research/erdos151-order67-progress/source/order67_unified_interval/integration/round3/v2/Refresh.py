"""Intersect v1 with order-25 exterior contact populations. Run after Replay.sh --cached or --full."""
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


def crosscheck(rows):
    # Use the specialist's independent score-based recurrence. Enumerate by
    # score deficit 126-Klower, including every vertex of cost at least four.
    sys.path.insert(0,str(PURE))
    from CheckContact import recurrence
    expected=set()
    for b in (0,1):
        possible=recurrence(b)
        for n0 in range(14):
            for n1 in range(14-n0):
                for n2 in range(28-n0-n1):
                    n=n0+n1+n2
                    score=3*n0+2*n1+n2
                    if score<17+2*b or not possible((0,n2,n1,n0)):
                        continue
                    for n4 in range(min(42-n,score-17-2*b)+1):
                        n3=42-n-n4
                        if (n==27 and n3) or (not b and 3*n3>25*(27-n)):
                            continue
                        if possible((n3,n2,n1,n0)):
                            expected.add((b,n0,n1,n2,n3,n4,126-score+n4))
    assert expected==set(rows)
    print('Score cross-check',len(expected),flush=True)


def prefixes(work):
    src=(PURE/'Contact.cpp').read_text()
    assert src.count('101-2*B')==1
    (work/'more.cpp').write_text(src.replace('101-2*B','109-2*B'))
    subprocess.run(['g++','-std=c++17','-O3',work/'more.cpp','-o',work/'more'],check=True)
    with (work/'more.csv').open('w') as f:
        subprocess.run([work/'more'],stdout=f,check=True)
    rows=list(read(work/'more.csv'))
    assert len(rows)==len(set(rows))==3311
    crosscheck(rows)
    assert {v for v in rows if v.Klower<=101-2*v.B}==set(read(PURE/'Contact.csv'))
    data={}
    for B in (0,1):
        for K in range(110-2*B):
            possible=[]
            for b,n0,n1,n2,n3,n4,lo in rows:
                if b!=B or lo>K or (lo<K and not n4):
                    continue
                q=[0]*n0+[1]*n1+[2]*n2+[3]*n3+[4]*n4
                assert len(q)==42 and sum(q)==lo
                q[-1]+=K-lo
                assert q[-1]<=13
                possible.append([sum(q[:i]) for i in range(43)])
            if possible:
                data[B,K]=list(map(min,zip(*possible)))
    assert sorted(data)==[(b,k) for b in [0,1] for k in range(100-2*b,110-2*b)]
    Catalogue.save(work,'Prefixes.csv','B K '+' '.join('L'+str(i) for i in range(43)),
                   ((*k,*v) for k,v in data.items()))
    return data


def extend(work,table):
    # Start with the same generated v1 C++ file. Reuse only unaffected supports.
    src=(work/'hall.cpp').read_text()
    def replace(old,new):
        nonlocal src
        assert src.count(old)==1
        src=src.replace(old,new)
    replace('bool search(Row', 'int L[2][110][43];\nbool search(Row')
    code='void initL(){\n'
    for (b,k),line in table.items():
        code+=''.join(f'L[{b}][{k}][{i}]={v};' for i,v in enumerate(line))+'\n'
    replace('int main(int argc,char**argv){',code+'}\nint main(int argc,char**argv){initL();')
    replace('if(l.H==33)continue;', 'if(l.H==33 || l.a!=25)continue;')
    replace('if(!allow)continue;', 'if(!allow || e>24)continue;')
    replace('if(floor<=min(end,5*a-D-2*b)', '''int maxRich=min(end,5*a-D-2*b);
                                if(b<=1){
                                    int K=125-e-u-2*b, support=r+m;
                                    if(K<100-2*b)continue;
                                    assert(K<=109-2*b && 42-support>=P);
                                    const auto *lower=L[b][K];
                                    if(c+lower[42-support]>K)continue;
                                    floor=max(floor,lower[P]);
                                    maxRich=min({maxRich,K-lower[42-P],K-c-lower[42-P-support]});
                                }
                                if(floor<=maxRich''')
    (work/'contact.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-O3',work/'contact.cpp','-o',work/'hall'],check=True)


def project(work,table):
    old={v[:6]:v for v in read(HERE.parent/'v1'/'Joint.csv.gz')}
    lite={k:v for k,v in old.items() if v.a!=25 or v.e<=24}
    assert counts(old)==(6460,388,38190)
    new={k:v for k,v in lite.items() if v.a!=25}
    for v in read(work/'Contact.csv'):
        assert v.a==25 and v.e<=24 and v[:6] not in new
        if v.aa<=1:
            assert v.K>=100-2*v.aa
            L=table[v.aa,v.K]
            n=v.m+v.r
            assert v.c+L[42-n]<=v.K
            assert L[v.P]<=v.rich<=v.K-max(L[42-v.P],v.c+L[42-v.P-n])
        new[v[:6]]=v
    print('After cap only',counts(lite),'after contact join',counts(new))
    for k,v in new.items():
        assert v[:6] in lite and v.X>=old[k].X and v.Xmax<=old[k].Xmax and not v.near & ~old[k].near
    print('Changed representatives',sum(v!=old[k] for k,v in new.items()),
          'minima up',sum(v.X>old[k].X for k,v in new.items()),
          'maxima down',sum(v.Xmax<old[k].Xmax for k,v in new.items()))
    save=Catalogue.save
    save(work,'Joint2.csv',' '.join(next(iter(old.values()))._fields),(new[k] for k in old if k in new))
    save(work,'Additional.csv','H a E D e j reason',
         ((*k,'contact' if k in lite else 'cap') for k in old if k not in new))
    def summary():
        for name,rows in [('v1',old),('cap25',lite),('joint',new)]:
            for h in ['all',*range(34,43)]:
                vs=[v for v in rows.values() if h=='all' or v.H==h]
                line=(name,h,*counts(vs),min(v.X for v in vs),max(v.Xmax for v in vs),
                      max(v.E for v in vs),min(v.X-v.E for v in vs))
                if name=='joint': print(*line)
                yield line
    save(work,'Counts2.csv','stage H states groups records Xmin Xmax Emax min_X_minus_E',summary())
    groups=defaultdict(list)
    for v in new.values():groups[v[:3]].append(v)
    save(work,'Groups2.csv','H a E states records Xmin Xmax emax Dmax',
         ((*k,counts(vs)[0],len(vs),min(v.X for v in vs),max(v.Xmax for v in vs),
           max(v.e for v in vs),max(v.D for v in vs)) for k,vs in sorted(groups.items())))
    assert counts(new)==(6245,377,36890)
    at42=[v for v in new.values() if v.H==42]
    assert counts(at42)==(167,5,438)
    assert all(v.X>=v.E+63 for v in at42)
    assert counts([v for v in at42 if v.X==v.E+63])==(33,5,55)
    assert counts([v for v in new.values() if v.X==77])==(35,15,92)
    assert all(p.a>25 for p in read(HERE.parent/'v1'/'Signs.csv.gz'))


if __name__=='__main__':
    work=Path(sys.argv[1]).resolve()
    assert hashlib.sha256((work/'hall.cpp').read_bytes()).hexdigest()=='023d990f1252675012360798bc1b42ce5e50cc0d9d2cffba7e78c7e30d5f584e'
    assert hashlib.sha256((work/'partner.lines').read_bytes()).hexdigest()=='744a119abc2b89432b0a9c7f87c8f05f29096886f3fdd6273102651ed680809f'
    subprocess.run(['sha256sum','--quiet','-c',BASE/'Layer.sha256'],cwd=work,check=True)
    # Keep the generated v1 executable and every original layer intact.
    parent=work
    work=parent/'refresh'
    work.mkdir(exist_ok=True)
    import shutil
    for name in 'hall.cpp newrules prices next trueE origins rates partner.lines'.split():
        shutil.copyfile(parent/name,work/name)
    (work/'empty').write_bytes(b'')
    table=prefixes(work)
    extend(work,table)
    run(work,'Contact',list(bounds())+cuts())
    project(work,table)
