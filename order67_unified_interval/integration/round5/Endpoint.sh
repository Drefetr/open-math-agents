#!/usr/bin/env bash
# Endpoint.sh /absolute/scratch [absolute-seed-file] [--full]
set -euo pipefail
unset PYTHONOPTIMIZE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"/../..
scratch=${1:?Supply an absolute scratch directory}
[[ $scratch == /* ]]
mkdir -p "$scratch"
tmp=$(mktemp -d "$scratch/endpoint.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export TMPDIR="$tmp"
seed=${2:-}
mode=${3:---quick}
if [[ $seed == --* ]]; then mode=$seed; seed=; fi
[[ $mode == --quick || $mode == --full ]]
if [[ -z $seed ]]; then
    seed=$tmp/seeds
    python3 -B critical_transfer/round3/Seeds.py "$seed"
fi
[[ $seed == /* && -f $seed ]]
three=hall/edge110/round4/three_bare
if [[ $mode == --full ]]; then
    # Upstream replay writes its build under the input directory.
    mkdir "$tmp/check"
    cp -R hall pure_neighbourhoods inactive_recurrence critical_transfer "$tmp/check/"
    (cd "$tmp/check" && bash "$three/Replay.sh")
else
    echo 'Using the published restoration censuses for three bare edges. Recomputing both weight passes.'
    python3 -B "$three/Profiles.py" > "$tmp/profiles"
    cmp "$tmp/profiles" "$three/Profiles.txt"
fi
python3 -B path_boundary/Join110.py
python3 -B hall/edge109/Paths.py "$seed"
python3 -B hall/edge109/Exchange.py > "$tmp/Cuts.csv"
cmp "$tmp/Cuts.csv" hall/edge109/Cuts.csv
python3 -B hall/edge109/PureFive.py > "$tmp/PureFive.csv"
cmp "$tmp/PureFive.csv" hall/edge109/PureFive.csv
python3 -B hall/edge109/Join.py integration/round4/Masks42.csv.gz
python3 -B - <<'PY'
import csv, gzip, sys
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path

assert __debug__
sys.path.insert(0, 'hall/edge109')
from Exchange import costs, rates
assert rates==[(66,0),(72,18),(78,30)]
cols='E e D aa u m5 m6 m7'.split()
def table(name):
    path=Path(name)
    with (gzip.open if path.suffix=='.gz' else open)(path,'rt') as f:
        data={}
        for row in csv.DictReader(f):
            key=tuple(int(row[c]) for c in cols)
            assert key not in data
            data[key]=row
    return data

# The 110 branch has a direct proof without the optional mixed-graph minimisation.
old=table('integration/round4/Masks42.csv.gz')
three=table('hall/edge110/round4/three_bare/Projection.csv')
assert {k:int(r['baseline_Xmask']) for k,r in old.items()
        if k[1]==20 and int(r['baseline_Xmask'])}=={k:int(r['inputXmask']) for k,r in three.items()}
why=Counter()
for key,row in three.items():
    E,e,D,B,u,f,g,h=key
    x=int(row['inputXmask'])
    y=int(row['retainedXmask'])
    z=int(old[key]['retained_Xmask'])
    assert e==20 and not z & ~x and y==(0 if B==3 else x)
    assert not (z & y)
    if B!=3:continue
    m=f+g+h
    if u:
        assert 99-u<99
        why['shortfall']+=1
    elif m:
        assert D-20>=3*m+2
        why['marked']+=1
    else:
        assert D==20 and 27*2>25*2
        why['centre']+=1
assert why=={'shortfall':138,'marked':231,'centre':3}
print('Three-bare 110 proof partition', sorted(why.items()))

# Independent forward DP on the same cost table as the published 109 checker.
# Use descending p, no sentinel, no clipping by the target c.
@cache
def forward(hist,r,slope):
    m=sum(hist)
    C=costs(r,15 if m==2 else 12)
    states={0:0}
    for p,count in zip((7,6,5),reversed(hist)):
        for _ in range(count):
            price={}
            for q in range(min(p,m-1)+1):
                j=p-q
                price[j]=min(C[k,j]-r*((k-2) if slope else int(k>=3))
                             for k in range(j,14-q))
                if (m,p,j)==(2,5,4):price[j]+=12
            new={}
            for c,cost in states.items():
                for j,t in price.items():
                    w=cost+t
                    if c+j not in new or new[c+j]>w:new[c+j]=w
            states=new
    return states

cuts=table('hall/edge109/Cuts.csv')
assert set(cuts)=={k for k in old if k[:2]==(18,18)}
live={}
for key,row in cuts.items():
    E,e,D,B,u,*h=key
    c=D-e-u
    K=107-2*B-u
    m=sum(h)
    N=15 if B<=4 else 0
    if not m:
        assert c==0
        gap=Fraction(11,4)*max(K-84,N)-(659-22*(e+2*B)-15*u)
    else:
        gap=max(forward(tuple(h),r,slope)[c]+r*(K-84 if slope else N)+300*(m==1)
                -(7890-(1320-2*lam)*B-450*u) for r,lam in rates for slope in (True,False))
    assert gap==Fraction(row['gap'])
    x=int(row['input_Xmask'])
    assert x>0 and x==int(old[key]['input_Xmask'])
    y=int(row['retained_Xmask'])
    assert y==(x if gap<=0 else 0)
    z=int(old[key]['retained_Xmask'])
    assert not z & ~x
    if y&z:live[key]=y&z
assert len(cuts)==2782 and Counter(k[3] for k in live)==dict(enumerate((55,184,59,614,247,1)))
k5=(18,18,18,5,0,0,0,0)
assert {k:x for k,x in live.items() if k[3]>=5}=={k5:(1<<138)-(1<<85)}
print('Forward verification of published 109 gaps',len(cuts),'B=5',k5,live[k5].bit_count(),'bits')
PY
