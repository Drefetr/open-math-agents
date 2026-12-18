"""Integer checks of the coverage margins and aggregate excess inequality."""
from itertools import combinations_with_replacement
from collections import Counter
import csv
import sys

for k in range(14):
    for ds in combinations_with_replacement([8,9,10], k):
        r, n, D = ds.count(8), ds.count(9), sum(ds)
        T = 5*k+8-r
        # The target margin is one quarter per nine, apart from disjoint
        # nonadjacent pairs of degree at most nine, handled separately.
        if k != 2 and k != 3:
            assert 4*min(D,23) <= 4*T-n
        if k == 2:
            assert 16*D <= 5*(4*T-n)  # adjacent pair
            overlap = 2 if max(ds) == 10 else 1
            assert 4*(D-overlap) <= 4*T-n
        if k == 3:
            assert 4*20 <= 4*T-n  # independent
            assert 4*(3*23+D) <= 5*(4*T-n)
            assert 4*(3*22+D+max(ds)) <= 5*(4*T-n)
assert 4*(77-2*4-68) >= 4


for a in range(24):
    for b in range(24-a):
        f=23-a-b
        A=b+2*f
        for z in range(116-A):
            E=115-A-z
            W=40*a+36*b+30*f-8*z
            slack=W+5*E+352-5*a+z-(56*a+68*b+77*f)
            assert 4*slack-(4*b-z-5*a) == 1891-73*A-3*f-47*z
            if 4*slack >= 4*b-z-5*a and A%2 == 0:
                assert A<=24

with open('domainFinish36.csv') as source:
    header,*rows = csv.reader(source)
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(header)
out.writerows(r for r in rows if int(r[5])<=24)
print(Counter(r[0] for r in rows if int(r[5])>24),file=sys.stderr)
