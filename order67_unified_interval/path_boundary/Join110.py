from pathlib import Path
import csv
root=Path(__file__).resolve().parents[1]/'hall'/'edge110'
def read(file,i,j):
    with file.open() as f:
        rows=list(csv.reader(f))[1:]
    out={tuple(map(int,r[:8])):(int(r[i]),int(r[j])) for r in rows}
    assert len(rows)==len(out)==588
    return out
orig=read(root/'Survivors.csv',10,10)
live={k:x for k,(x,_) in orig.items()}
for source,i in [('four_bare/Cuts.csv',9),('pure/Cuts.csv',11),('three_bare/Projection.csv',10)]:
    cuts=read(root/'round4'/source,8,i)
    assert cuts.keys()==orig.keys()
    for k,(x,y) in cuts.items():
        assert orig[k][0]==x and x&y==y
        live[k]&=y
    print(source,sum(bool(v) for v in live.values()),sum(v.bit_count() for v in live.values()))
assert not any(live.values())
