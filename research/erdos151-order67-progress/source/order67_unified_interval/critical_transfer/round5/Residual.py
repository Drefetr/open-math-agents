"""An integral aggregate at M=114. No common graph is asserted."""
from collections import Counter
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

test = [
    (6, (1330,)*8),
    (4, (330,330,330,1210,1300,1310,1320,1320,1320)),
    (4, (330,330,330,1300,1320,1320,1320,1320,1420)),
    (12,(330,330,1220,1310,1320,1320,1320,1430,1440)),
]


def check(path):
    rows={tuple(map(int,line.split())) for line in path.open()}
    same,mixed=Counter(),Counter()
    t=0
    for n,r in test:
        d=len(r)
        assert (114,d,*r) in rows
        for x in r:
            if x//1000==d-8:
                same[x]+=n
            else:
                mixed[x%1000]+=n*(17-2*d)
            t+=n*(x//100%10)
    assert not any(mixed.values()) and all(v%2==0 for v in same.values())
    assert sum(n*len(r) for n,r in test)==228 and t==6*116
    assert sum(x//10%10*v for x,v in same.items())==6*44
    print("M=114 aggregate", [(n,len(r)) for n,r in test], "T=116")


if __name__=="__main__":
    check(Path(sys.argv[1]))
