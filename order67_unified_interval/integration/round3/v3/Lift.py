"""Cross-check every H=42 X mask by repricing before the histogram join."""
import gzip
import sys
from pathlib import Path
from collections import defaultdict
from Transfer import ACTIVE, INACTIVE, read, Catalogue
sys.path.insert(0,str(INACTIVE))
import Fibre42


def lift(work):
    src=Fibre42.specialise()
    def replace(old,new):
        nonlocal src
        assert src.count(old)==1,old
        src=src.replace(old,new)
    replace('using Hits=bitset<169>;', 'using Hits=bitset<169>;\nmap<array<int,3>,array<int,43>> lower42;')
    lines=['    assert(argc==9);']
    for b,e,K,*bounds in read(work/'Diameter.csv'):
        assert len(bounds)==43
        lines.append('lower42[{%d,%d,%d}]={%s};'%(b,e,K,','.join(map(str,bounds))))
    replace('    assert(argc==9);','\n'.join(lines))
    replace('l.e>28','l.e>22')
    replace('    assert(live==727);','')
    replace('if(floor>min(end,5*a-D-2*b))continue;', '''int capRich=min(end,5*a-D-2*b);
                                if(b<4){
                                    int K=125-e-u-2*b;
                                    auto it=lower42.find({b,e,K});
                                    if(it==lower42.end())continue;
                                    assert(P+m<=42 && r==0);
                                    const auto &L=it->second;
                                    if(c>K-L[42-m])continue;
                                    if(floor<L[P])floor=L[P];
                                    capRich=min(capRich,K-L[42-P]);
                                    capRich=min(capRich,K-c-L[42-m-P]);
                                }
                                if(floor>capRich)continue;''')
    # Generate the full repriced histogram distribution before intersecting.
    Fibre42.specialise=lambda:src
    data=gzip.decompress((INACTIVE/'Layers42.dat.gz').read_bytes())
    assert data==Fibre42.extract(work.parent)
    allowed={v[:8]:v.Xmask for v in read(INACTIVE/'Residual.csv.gz')}
    assert sum(m.bit_count()!=m.bit_length()-(m&-m).bit_length()+1 for m in allowed.values())==491
    upper={(v.E,v.e,v.D,v.B,v.u,v.n):v for v in read(ACTIVE/'Supports.csv')}
    kept={}
    for v in Fibre42.execute(data):
        k=v[:8]
        mask=v[-1]&allowed.get(k,0)
        if mask:
            bound=upper[(*k[:5],sum(k[5:]))]
            assert bound.c==k[2]-k[1]-k[4]
            allowed_interval=sum(1<<x for x in range(max(bound.Xmin,bound.cutMin),
                                                       min(bound.hist,bound.scalar,bound.Xmax)+1))
            mask &= allowed_interval
        if mask:
            assert k not in kept
            kept[k]=mask
    union=defaultdict(int)
    for k,v in kept.items():union[k[:3]]|=v
    assert union=={v[:3]:v.Xmask for v in read(work/'Exact42.csv')}
    assert len(kept)==16518 and sum(m.bit_count() for m in kept.values())==350299
    print('Joint histograms and X pairs',len(kept),sum(v.bit_count() for v in kept.values()))
    for E in (16,18,20,22):
        subset=[(k,v) for k,v in kept.items() if k[0]==E]
        print('E',E,len(subset),sum(v.bit_count() for k,v in subset),
              'tight',sum((v>>(E+63))&1 for k,v in subset))
    print('E22 at 87',[k for k,m in kept.items() if k[0]==22 and (m>>87)&1])
    Catalogue.save(work,'Hist42.csv','E e D aa u m5 m6 m7 Xmin Xmax Xmask',
                   ((*k,(m&-m).bit_length()-1,m.bit_length()-1,m) for k,m in sorted(kept.items())))


if __name__=='__main__':
    lift(Path(sys.argv[1]).resolve()/'transfer')
