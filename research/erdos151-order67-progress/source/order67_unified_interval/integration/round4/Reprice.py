"""Reduced, smaller-H audit at a=25. Repack with --layers after the v3 replay."""
from pathlib import Path
from functools import cache
from collections import Counter,defaultdict
import argparse
import csv
import gzip
import hashlib
import sys
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
V3=BASE/'round3'/'v3'
sys.path.insert(0,str(BASE.parent/'inactive_recurrence'/'round3'))
sys.path.insert(0,str(V3.parent))
import Fibre42
from Prices110 import costs,base
from Projection import save,counts,bounds as endpoints
from Search import bounds,read
from CrossingHall import cuts

if not __debug__:
    raise RuntimeError('Enable assertions')

def digest(data):
    return hashlib.sha256(data).hexdigest()

assert digest((V3/'Joint3.csv.gz').read_bytes())=='c6ff688bb8a4111817deaf7a25acb194b318f59df9c9dd56319a55305f7ae844'
assert digest((V3/'Diameter.csv').read_bytes())=='3b4a3b84edaca56d869b01abbccb8964d0246437e7669c644cccaa505a80e669'
assert digest(Path(Fibre42.__file__).read_bytes())=='6a7a486ce2c1ff29d2038ecd18bbeeb219e4e1d54994b768417e3cc8954e47a5'
old={v[:6]:v for v in read(V3/'Joint3.csv.gz') if v.a==25 and v.H<42}
assert len(old)==1376 and all(34<=v.H<=41 and v.j==1 and 16<=v.E<=v.e<=22 for v in old.values())

def extract(layers):
    manifest={file:d for d,file in map(str.split,(BASE/'Layer.sha256').read_text().splitlines())}
    def load(name):
        raw=(layers/name).read_bytes()
        assert digest(raw)==manifest[name],name
        return raw.decode('ascii').splitlines()
    boxes,ids,selected={},{},[]
    for line in load('next'):
        if line.startswith('0 '):
            _,index,values=line.split(' ',2)
            boxes[index]=values
        elif tuple(map(int,line.split(' ',6)[:6])) in old:
            parts=line.split()
            index=parts[21]
            if index not in ids:
                ids[index]=str(len(ids))
                selected.append(f'0 {ids[index]} {boxes[index]}')
            parts[21]=ids[index]
            selected.append(' '.join(parts))
    headers=('d 25 ','c 25 ',*(f'r {h} 25 ' for h in range(34,42)))
    data={'next':selected,'newrules':[line for line in load('newrules') if line.startswith(headers)]}
    for name in ('prices','trueE','rates'):
        data[name]=[line for line in load(name) if line.startswith('25 ') and 16<=int(line.split()[1])<=22]
    return b'\0'.join(('\n'.join(data[name])+'\n').encode('ascii') for name in Fibre42.NAMES)

def specialise():
    # Fibre42 enumerates all feasible X at every fixed bare count. Restore
    # the ordinary same-m dominance for r>0 since no new test uses f,g,h.
    src=Fibre42.specialise()
    def patch(old,new):
        nonlocal src
        assert src.count(old)==1,old
        src=src.replace(old,new)
    original=(BASE/'Fibre.cpp').read_text()
    patch(src[src.index('const vector<Mix>& options'):src.index('int ceiling(Wide')],
          original[original.index('const vector<Mix>& options'):original.index('int ceiling(Wide')])
    patch('map<array<int,8>, Hits> rows;', '''map<array<int,7>, Hits> rows;
map<array<int,3>,array<int,43>> lower25;
vector<array<I,6>> hall25;
''')
    patch('l.H==42 && l.a==25 && l.j==1 && l.tm==1','34<=l.H && l.H<=41 && l.a==25 && l.j==1')
    patch('!t && !mix0.v.z && aa>=0','r>0 && aa>=0')
    i=src.index('                auto it=closure.find(')
    patch(src[i:src.index('                for(int x=max(lower',i)],'''
                bool ok=true;
                for(auto [coef,beta,s,g,rhs,zero]:hall25)
                    if(!(b && zero) && Wide(coef)*e+Wide(beta)*b+Wide(s)*u+Wide(g)*c>rhs){ok=false;break;}
                if(!ok)continue;
                assert(r+m<=42);
                int threshold=77;
                if(b<=3){
                    int K=125-e-u-2*b,npos=r+m;
                    auto it=lower25.find({b,e,K});
                    if(it==lower25.end() || c>K-it->second[42-npos])continue;
                }
                hits[b]=&rows[{H,E,e,D,b,u,m}];
''')
    patch('if(x%2==parity)pending','if(x%2==parity && !hits[b]->test(x))pending')
    patch('            for(auto family:families[l.box]){','            if(none_of(pending,pending+169,[](int n){return n;}))continue;for(auto family:families[l.box]){')
    patch('if(floor>min(end,5*a-D-2*b))continue;', '''int capRich=min(end,5*a-D-2*b);
                                if(b<=3){
                                    int K=125-e-u-2*b,npos=r+m;
                                    auto it=lower25.find({b,e,K});
                                    if(it==lower25.end())continue;
                                    assert(P+npos<=42);
                                    const auto &L=it->second;
                                    if(c>K-L[42-npos])continue;
                                    floor=max(floor,L[P]);
                                    capRich=min({capRich,K-L[42-P],K-c-L[42-npos-P]});
                                }
                                if(floor>capRich)continue;''')
    lines=['    assert(argc==9);']
    for b,e,K,*L in read(V3/'Diameter.csv'):
        assert len(L)==43
        lines.append('lower25[{%d,%d,%d}]={%s};'%(b,e,K,','.join(map(str,L))))
    for a,*v in list(bounds())+cuts():
        if a==25:
            lines.append('hall25.push_back({%s});'%','.join(map(str,v)))
    patch('    assert(argc==9);','\n'.join(lines))
    patch('out<<"E,e,D,aa,u,m5,m6,m7,Xs','out<<"H,E,e,D,aa,u,m,Xs')
    patch('if(l.H!=42 || l.e>28)continue;','')
    patch('assert(live==727);','assert(total==1376 && live==total);')
    patch('live at H=42','live at H<42')
    return src

def execute(work,data):
    for name,part in zip(Fibre42.NAMES,data.split(b'\0'),strict=True):
        (work/name).write_bytes(part)
    source=work/'enumerate.cpp'
    binary=work/'enumerate'
    source.write_text(specialise())
    subprocess.run(['g++','-std=c++17','-O3',source,'-o',binary],check=True)
    table=work/'histograms.csv'
    subprocess.run([binary,*(work/name for name in Fibre42.NAMES[:3]),table,work/'trueE','-','-',work/'rates'],check=True)
    return table


C=costs()
SLOPES=((0,78),(78,0),(36,42),(60,18),(72,6),(0,0))
INF=10**8
assert all(C[k,0]>=base(k) for k in range(14))
assert all(C[k,0]>=s*(k-2)+t*(k>=3) for k in range(14) for s,t in SLOPES)
assert all(C[k,j]>=78*(k>=3)+max(0,36*(j-1),102*j-168) for k,j in C)

def profiles(work):
    d=defaultdict(dict)
    for B,total in [(2,237),(3,1689)]:
        seen=set()
        for line in (work/f'w{B}').read_text().splitlines():
            key,*data=line.split()
            H,a,b,c,n,L=map(int,data)
            assert key=='H' and H==b+2*c+3*n+4*L and a+b+c+n+L==42 and n+L>=15
            assert line not in seen
            seen.add(line)
            if n+L==15 and a+b>=6:
                continue
            for K in range(H,110-2*B):
                R=K-H
                if R>9*L:continue
                p=60*a+78*n+270*L+240*R
                data=d[B,K]
                data[L,R]=min(data.get((L,R),INF),p)
        assert len(seen)==total
    return {k:sorted((v,L,R) for (L,R),v in t.items()) for k,t in d.items()}

@cache
def choices(low,n,slope):
    # Inactive lows have positive marked degree at least five and bare degree at most five.
    # Collapse choices of k only when their charges use the same resources.
    best={}
    for deg in range(5,14 if low else 8):
        for j in range(max(0,deg+1-n),deg+1):
            for k in range(j,j+1+min(5 if low else 13,13-deg)):
                if slope is None:
                    key=(j,int(k>=4),max(0,k-4))
                    v=C[k,j]-base(k)
                else:
                    s,t=slope
                    key=(j,0,0)
                    v=C[k,j]-s*(k-2)-t*(k>=3)
                best[key]=min(best.get(key,INF),v)
    return [(*k,v) for k,v in sorted(best.items())]

@cache
def price(m,r,n,c,slope,L=0,R=0):
    if not (m or r):return 0 if c==0 else INF
    if c>7*m+13*r:return INF
    best=INF
    for j,l,o,v in choices(not m,n,slope):
        if j>c:break
        if l<=L and o<=R:
            rem=price(max(0,m-1),r-int(not m),n,c-j,slope,L-l,R-o)
            if rem!=INF:best=min(best,v+rem)
    return best

@cache
def test(H,e,D,B,u,m,stage):
    K=125-e-2*B-u
    c=D-e-u
    r=42-H
    n=r+m
    assert n>0 and c>=5
    allowed=19770+102*B-660*(e+2*B)-450*u
    # At stage one the four-bare restoration gives N>=15 also at B=4.
    # Stage two changes the coverage score for the unique positive exterior
    # position. Its ordinary cost floor uses loss alone (k>=j>=5).
    reserve=1170 if B<=3 or (B==4 and stage>=1) else 0
    if stage>=2 and n==1:
        assert m==0 and c>=5
        allowed-=300
    # Apply separate necessary tests. Keep the first failed reason.
    if B==2 and K<100:return 'restore'
    if reserve and allowed<reserve+max(0,102*c-168*n):return 'marked'
    if B==3 and e==22 and c==5:
        assert not u and n==1 and H==41
        return 'spokes'
    if 78*(K-84)>allowed:return 'slope78'
    # ai counts marked A-inactive edges. When c is too small for
    # Peeling on all positive exterior vertices, at least one exceeds 7.
    amin=max(0,c-7*m,(9-n) if c<3*n+2 else 0)
    for ai in range(amin,min(c,13*r)+1):
        x=c-ai
        if m and x+min(m*r,13*r-ai)<max(3*m+2,(0,5,9,12,15)[m] if m<5 else 0):continue
        if reserve and reserve+max(0,102*x-168*m,36*(x-m))+max(0,102*ai-168*r,36*(ai-r))>allowed:continue
        break
    else:return 'peeling'
    for rate in SLOPES:
        s,t=rate
        if price(m,r,n,c,rate)+s*(K-84)+t*15*bool(reserve)>allowed:return 'degrees'
    if B in (2,3):
        for v,L,R in PROFILES.get((B,K),[]):
            if c>3*n+L+R:continue
            if v+price(m,r,n,c,None,L,R)<=allowed:break
        else:return 'weights'
    return 'keep'

def reprice(table,out):
    totals=Counter()
    prior=defaultdict(int)
    baseline=defaultdict(int)
    restore4=defaultdict(int)
    final=defaultdict(int)
    bits=Counter()
    def ledger():
        prev=()
        with table.open() as stream:
            rows=csv.reader(stream)
            assert next(rows)=='H E e D aa u m Xs'.split()
            for *row,bitstring in rows:
                key=tuple(map(int,row))
                mask=int(bitstring,2)
                assert key>prev and mask
                prev=key
                H,E,e,D,B,u,m=key
                rec=(H,25,E,D,e,1)
                prior[rec]|=mask
                reason=test(H,e,D,B,u,m,0)
                if reason=='keep':
                    baseline[rec]|=mask
                    if B==4 and test(H,e,D,B,u,m,1)!='keep':
                        reason='restore4'
                    else:
                        restore4[rec]|=mask
                        if 42-H+m==1 and test(H,e,D,B,u,m,2)!='keep':
                            reason='sole300'
                assert (reason=='keep')==(test(H,e,D,B,u,m,2)=='keep')
                totals[reason]+=1
                bits[reason]+=mask.bit_count()
                retained=mask if reason=='keep' else 0
                assert not retained & ~mask
                if retained:final[rec]|=retained
                yield *key,mask,mask if reason in ("restore4","sole300","keep") else 0,retained,reason
    save(out,'Support25.csv.gz','H E e D aa u m Xmask baseline retained reason',ledger())
    assert (sum(totals.values()),sum(totals[k] for k in ('restore4','sole300','keep')))==(140339,112482)
    assert (sum(bits.values()),sum(bits[k] for k in ('restore4','sole300','keep')))==(1899503,1513446)
    assert counts(prior)==(554,31,1376) and counts(baseline)==(499,30,1128)
    assert (totals['restore4'],bits['restore4'],totals['sole300'],bits['sole300'])==(4070,64937,39,1728)
    assert (totals['keep'],bits['keep'])==(108373,1446781)
    assert baseline.keys()==restore4.keys()==final.keys()
    assert all((baseline[k]&restore4[k])==restore4[k] and (restore4[k]&final[k])==final[k] for k in final)
    assert [sum(m.bit_count() for m in t.values()) for t in (baseline,restore4,final)]==[21227,21121,21120]
    assert not any(k[0]==41 and k[4]==22 for k in final)
    assert set(prior)==set(old)
    assert all(endpoints(m)==(old[k].X,old[k].Xmax,old[k].near) for k,m in prior.items())
    assert all(not m&~prior[k] for k,m in final.items())
    save(out,'Records25.csv','H a E D e j Xmask baseline retained',
         ((*k,m,baseline.get(k,0),final.get(k,0)) for k,m in sorted(prior.items())))
    print('Support counts',totals,sum(totals.values()),'X pairs',bits,sum(bits.values()))
    for stage,records in [('base',baseline),('restore4',restore4),('sole300',final)]:
        print(stage,*counts(records),sum(m.bit_count() for m in records.values()),'record X pairs')
    print('Record counts',counts(prior),counts(final),'changed bounds',sum(endpoints(prior[k])!=endpoints(m) for k,m in final.items()))
    print('Record X pairs',sum(m.bit_count() for m in prior.values()),sum(m.bit_count() for m in final.values()))
    for s in range(34,42):
        print(s,counts([k for k in prior if k[0]==s]),counts([k for k in final if k[0]==s]))
    print('e=22',counts([k for k in final if k[4]==22]))

def main(out,layers):
    global PROFILES
    data=gzip.decompress((HERE/'Reprice.dat.gz').read_bytes())
    assert digest(data)=='1a8b65ffcbe49602463b03f347a346ddde3b93794e7714b5e11daf38cdcafd1c'
    if layers:
        assert extract(layers)==data
    out.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=out) as tmp:
        work=Path(tmp)
        table=execute(work,data)
        binary=work/'weights'
        subprocess.run(['g++','-O3','-std=c++17',HERE/'Recursion110.cpp','-o',binary],check=True)
        # Also check equality with the pinned outputs of Weights110.cpp at
        # these larger targets. Smaller e permits more than six excesses.
        for B,pinned in [(2,'f4255b72ec18214d77ac2bb20f3eb03ca3acb32f1bfdede9449e497e904520ad'),
                         (3,'4bba266b798c7ca6869b4ef9f748e684442c3df333619f8c3d8a37e0ccc870a9')]:
            raw=subprocess.check_output([binary,str(B),str(109-2*B)])
            assert digest(raw)==pinned
            (work/f'w{B}').write_bytes(raw)
        PROFILES=profiles(work)
        reprice(table,out)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path)
    ap.add_argument('--layers',type=Path,help='verify the packed inputs against the full v3 build directory')
    args=ap.parse_args()
    main(args.output.resolve(),args.layers)
