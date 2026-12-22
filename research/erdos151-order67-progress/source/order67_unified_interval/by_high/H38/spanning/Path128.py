"""Integer replay for the n=29 path omission bound at M=128."""
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
root = next(p for p in Path(__file__).resolve().parents if p.name=='order67_unified_interval')
sys.path.insert(0,str(root/'simultaneous_selection/round5'))
from PathRank import gain

for i in (1,2):
    g=[gain(k,i) for k in range(6-i,13)]
    assert g==sorted(g)

gaps=[]
cases=[(3,18,7),(3,20,6),(3,22,5)]
cases.extend((r,drop,8-r) for r,drop in enumerate([24,26,28,28,28,28],4))
for r,drop,floor in cases:
    lower=760*(29-r-3)+312
    upper=1524*(24-drop)+sum(max(1524*(8-k)+gain(k,i)
        for k in range(max(floor,6-i),13)) for i in (1,2,1))
    assert lower > upper
    gaps.append(lower-upper)
assert gaps==[126,546,244,1230,3518,5806,5046,4286,3526]
print("Path128 gaps",gaps)
