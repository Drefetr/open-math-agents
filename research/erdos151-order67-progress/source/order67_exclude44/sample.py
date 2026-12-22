"""Write allowed induced neighbourhood signatures for the degree-nine branch."""
from itertools import combinations
import sys
sys.path.insert(0,'../order67_exchange45')
from link9 import L
for a in L:
    n=len(a)
    if max(map(len,a))>4:continue
    t=sum(map(len,a))//2
    for d in range(min(9,n)+1):
        for h in combinations(range(n),d):
            k=set(h)
            sig=sorted(len(a[i]&k) for i in h)
            print(n,t,d,*sig)
