#!/usr/bin/env bash
# Argument: a fresh working directory outside the repository. Keep seeds for other replays.
set -euo pipefail
unset PYTHONOPTIMIZE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
mkdir -p "${1:?supply a fresh working directory}"
out=$(cd "$1" && pwd)
export TMPDIR="$out"
cd "$(dirname "$0")/../../critical_transfer/round4"
python3 -B ../round3/Seeds.py "$out/seeds"
echo "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a  $out/seeds" | sha256sum -c -
g++ -std=c++17 -O3 Links.cpp -o "$out/links"
"$out/links" "$out/seeds" "$out/small" "$out/raw"
python3 -B Floor.py "$out/small" | diff -u Floor.csv -
python3 -B ../../path_boundary/Joint108.py "$out/seeds" | diff -u ../../path_boundary/Joint108.csv -

# Independent all-population check. No survivor list, LP or reverse-row iteration.
python3 -B - "$out/seeds" <<'PY'
import csv, gzip, sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path
if not __debug__:
    raise RuntimeError('Assertions required')
for k,r,s,gap in [(2,0,6,1216),(2,1,4,480),(3,3,9,36),(4,5,12,1904),(5,8,15,724)]:
    assert 760*(22-k)+312 - 1524*(16-8*k+2*r+s) - 368*(20-s) == gap > 0

def vertices(mask):
    return {i for i in range(mask.bit_length()) if mask>>i&1}

def expand(seed):
    d,*v=map(int,seed.split())
    G=[vertices(m) for m in v[:d]]
    h,_,f,n,*paths=v[d:]
    H,F=vertices(h),vertices(f)
    L=set(range(d))-H
    assert n==len(paths) and F<=H
    if any(not L<=vertices(m) for m in paths):return
    for size in range(0, min(len(H-F),22-d-len(H)-len(F))+1):
        for chosen in combinations(sorted(H-F),size):
            A=F|set(chosen)
            labels=[10*len(g)+len(g&H) for g in G]
            mixed=[(labels[i],len(G[i]&A)) for i in (H-A if d==8 else L)]
            yield d,G,H,L,A,labels,mixed

seeds=Path(sys.argv[1]).read_text().splitlines()
assert len(seeds)==6591
offers={8:set(),9:set()}
for seed in seeds:
    for d,*_,mixed in expand(seed):
        offers[d].update(t for t,k in mixed)
common=offers[8]&offers[9]
assert common=={22,32,33,44}
price={22:[5,6,5],32:[6,8,8],33:[5,7,7,8],44:[5,5,4,4,4]}
cost={}
small=[]
for seed in seeds:
    for d,G,H,L,A,lab,mixed in expand(seed):
        if any(t not in common for t,k in mixed):continue
        fee=sum(price[t][k] for t,k in mixed)
        key=d,len(H-A)+(d==9),len(A)
        x=7*len(A)+(fee if d==8 else -fee)
        cost[key]=min(cost.get(key,x),x)
        if not A:small.append((d,G,H,L,lab))

gaps={}
empty=set()
for c,r,u in product(range(9),range(6),range(5)):
    b=16-2*c-3*r-4*u
    if b<0 or c+r+u==0:continue
    a=25-b-c-r-u
    demand=0
    for d,count in ((8,a),(9,b)):
        if not count:continue
        choices=[v for (degree,n,k),v in cost.items() if degree==d and n<=b and k<=c+r+u]
        if not choices:
            empty.add((a,b,c,r,u))
            break
        demand+=count*min(choices)
    else:
        gap=demand-7*(10*c+11*r+12*u)
        assert gap>0
        gaps[a,b,c,r,u]=gap
assert empty=={(21,0,0,0,4),(20,1,0,1,3)}
assert len(gaps)==61 and min(gaps.values())==gaps[10,14,1,0,0]==2
print('108 edges, at least one large vertex:',len(empty),'missing rows,',len(gaps),'strict gaps, minimum',min(gaps.values()))

# All-small case. First force the light matching and exactly four light neighbours per nine.
assert all(len(L)<=(1 if d==8 else 4) for d,G,H,L,lab in small)
assert [q for q in range(5) if 72-2*q<=16*4]==[4]
for d,G,H,L,lab in small:
    t=sum(map(len,G))//2
    if d==8:
        M=[lab[i] for i in H]
        if L:
            assert t<=12 and sorted(M)==[32]*3+[33]*4
        else:
            assert M.count(44)<=2 and (44 in M or t+M.count(22)<=14)
    elif len(L)==4:
        M=[lab[i] for i in L]
        assert M.count(32) in (0,2)
        assert t<=15-2*(32 in M)+int(22 in M or 44 in M)
        # Possible location i of the unique unmatched light.
        for i in L:
            if lab[i]==32 or any(lab[j] in (22,44) for j in L-{i}):continue
            assert G[i]<=H
            assert sum(lab[j]==30 for j in G[i])==(2 if lab[i]==44 else 0)
assert 8*3==2*12 and 8*12+12*13+4*15+14==326<3*109
print('108 edges, no large vertices: at most 326 triangle incidences, need 327')

with gzip.open('../../integration/round4/Reduced.csv.gz','rt') as f:
    rows=[tuple(int(r[k]) for k in 'H a E D e j'.split()) for r in csv.DictReader(f)]
assert len(set(rows))==len(rows)==35415
def counts(part):
    return len({r[:4] for r in part}),len({r[:3] for r in part}),len(part)
cut=[r for r in rows if r[1]==25 and r[2]==16]
assert counts(cut)==(227,9,674)
assert Counter(r[0] for r in cut)==dict(enumerate([33,47,59,67,76,83,98,104,107],34))
large=[r for r in rows if r[1]==26]
assert counts(large)==(1208,60,6480)
assert counts([r for r in large if r[2]<26])==(868,38,4882)
assert counts([r for r in large if r[2]>=26])==(340,22,1598)
assert Counter(r[2] for r in large)==dict(zip(range(16,33,2),[1300,1057,810,593,1122,775,477,252,94]))
print('a=25 E=16:',counts(cut),'a=26 total:',counts(large),'forced spanning:',counts([r for r in large if r[2]<26]))
PY
