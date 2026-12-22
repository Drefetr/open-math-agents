"""Optional intersection with Agent 6's round-four Masks42.csv.gz."""
import csv
import gzip
import sys
from pathlib import Path
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")
here=Path(__file__).resolve().parent
def parse(f, index):
    out={}
    for row in csv.reader(f):
        if row[:2]!=['18','18']: continue
        key=tuple(map(int,row[:8]))
        assert key not in out
        out[key]=(int(row[8]),int(row[index]))
    return out

def report(label,masks):
    live={k:v for k,v in masks.items() if v}
    print(label,len(live),sum(v.bit_count() for v in live.values()),
          len({k[2] for k in live}),sorted(Counter(k[3] for k in live).items()))
    return live

with (here/'Cuts.csv').open() as f:
    cuts=parse(f,9)
with gzip.open(here.parents[1]/'integration/round3/v3/Hist42.csv.gz','rt') as f:
    src=parse(f,10)
assert cuts.keys()==src.keys()
assert all(x==src[k][1] and not (y & ~x) for k,(x,y) in cuts.items())
report('v3', {k:v for k,(_,v) in src.items()})
live=report('after', {k:v for k,(_,v) in cuts.items()})
assert [k for k in live if k[3]>=5]==[(18,18,18,5,0,0,0,0)]
if len(sys.argv)>1:
    with gzip.open(sys.argv[1],'rt') as f:
        old=parse(f,10)
    assert old.keys()==cuts.keys()
    assert all(x==cuts[k][0] and not (y & ~x) for k,(x,y) in old.items())
    report('round4',{k:y for k,(x,y) in old.items()})
    report('after',{k:y&cuts[k][1] for k,(x,y) in old.items()})
