"""In a 9-link at most five one-vertex deletions can retain a critical 8-link."""
from pathlib import Path
from itertools import combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from Order67G11CoreEight import codes

def possible(G,i):
    N=[v for v in range(9) if v!=i]
    if any(len(G[v]-{i})<2 for v in N): return False
    E=[(u,v) for u,v in combinations(N,2) if v in G[u]]
    # Fix the side of vertex 8. Complementation covers the other masks.
    return all(sum(((a>>u)^(a>>v))&1 for u,v in E)<=len(E)-2 for a in range(256))

def check_nine():
    assert __debug__
    rows=codes(8)
    assert len(rows)==7
    totals=[0]*10
    for row in rows:
        F=[{j for j in range(8) if row>>(9*i+j)&1} for i in range(8)]
        for a in range(256):
            S={i for i in range(8) if a>>i&1}
            if any(F[i]&S for i in S): continue
            G=[F[i]|({8} if i in S else set()) for i in range(8)]+[S]
            can=sum(possible(G,i) for i in range(9))
            assert 1<=can<=5
            totals[can]+=1
    print('9-links grouped by number of permissible deletions',totals)
if __name__=='__main__': check_nine()
