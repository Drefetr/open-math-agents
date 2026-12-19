"""Read-only intersection with the concurrent four-bare table. No overlay changes."""
import csv
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
folder = Path(__file__).resolve().parent
key = 'E e D aa u m5 m6 m7'.split()


def read(path, mask, keep, target):
    rows = {}
    with path.open() as f:
        for row in csv.DictReader(f):
            t = tuple(int(row[name]) for name in key)
            a,b = int(row[mask]),int(row[keep])
            assert t not in rows and a>0 and b==(0 if t[3]==target else a)
            rows[t]=(a,b)
    return rows


a = read(folder/'Projection.csv','inputXmask','retainedXmask',3)
b = read(folder.parent/'four_bare'/'Cuts.csv','Xmask','retained_Xmask',4)
assert len(a)==588 and a.keys()==b.keys()
joint = {}
for t in a:
    assert a[t][0]==b[t][0]
    m = a[t][1] & b[t][1]
    if m:
        joint[t] = m
assert len(joint)==15 and all(not any(t[5:]) for t in joint)
print('Combined rows, X bits, (E,D) pairs',len(joint),sum(m.bit_count() for m in joint.values()),
      len({(t[0],t[2]) for t in joint}))
print('Remaining (B,u,D)',sorted({(t[3],t[4],t[2]) for t in joint}))
