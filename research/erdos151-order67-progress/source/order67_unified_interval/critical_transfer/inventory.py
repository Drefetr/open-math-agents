"""Retain every prior ten profile supported by some local assignment."""
import csv
import sys
from collections import Counter
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
bins = {}
for line in open(sys.argv[1]):
    t, j, k, *counts = map(int, line.split())
    assert len(counts) == 5 and (t, j, k) not in bins
    bins[t, j, k] = counts
assert len(bins) == 330
print("Counts by minimum M (105, 106, 107, 108, excluded)", *map(sum, zip(*bins.values())))
cnt = Counter()
flags = Counter()
pop = set()
with open(sys.argv[2]) as src, open(sys.argv[3], "w") as dst:
    reader = csv.reader(src)
    writer = csv.writer(dst, lineterminator="\n")
    writer.writerow(next(reader))
    for row in reader:
        a,b,f,j,k,t,e,u = map(int, row)
        M = 96+b//2+f
        assert M-80+t-j-2*k == e and 105 <= M <= 108
        if sum(bins[t,j,k][:M-104]):
            writer.writerow(row)
            cnt[M] += 1
            flags[M] += u
            pop.add((M, f))
print("Populations, profiles, possible maxima", len(pop), sum(cnt.values()),sum(flags.values()))
for M in sorted(cnt):
    print("M, profiles, possible maxima", M, cnt[M], flags[M])
