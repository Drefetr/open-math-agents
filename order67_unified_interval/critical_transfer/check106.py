"""Test each ten link at 106 edges with the total contact inequality."""
import sys
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
links = [tuple(map(int, line.split()))[1:] for line in Path("links19.txt").read_text().splitlines()]
profiles = set()
for line in Path("frontier.csv").read_text().splitlines()[1:]:
    a,b,F,j,k,t,e,flag = map(int,line.split(','))
    if b // 2 + F == 10:
        profiles.add((F,j,k,t))
assert len(profiles) == 151

@cache
def prescriptions(i):
    """A bit per colouring. Bit index is the word of colours on link edges."""
    graph = links[i]
    edges = [(u,v) for u,v in combinations(range(10),2) if graph[u] >> v & 1]
    full = (1 << (1 << len(edges))) - 1
    zeros = [full // ((1 << (1 << j)) + 1) for j in range(len(edges))]
    blocked = full
    for spokes in range(1024):
        good = full
        for j,(u,v) in enumerate(edges):
            if spokes >> u & 1 and spokes >> v & 1:
                good &= zeros[j]
            if not (spokes >> u & 1) and not (spokes >> v & 1):
                good &= full ^ zeros[j]
        blocked &= ~good
    out = []
    for X in range(1024):
        if any(X & Y == Y for Y in out):
            continue
        words = blocked
        for j,(u,v) in enumerate(edges):
            if X >> u & 1 and X >> v & 1:
                words &= zeros[j]
        if not words:
            out.append(X)
    return out

def possible(i,t,m,f):
    graph = links[i]
    assert len(graph) == 10 and sum(x.bit_count() for x in graph) == 2*t
    s = m.bit_count() + f.bit_count()
    D = 28 + s - 2*t
    e = 26 + t - s
    d = max(3 if e <= 35 else 1, 4 - D)
    weights = [(m >> j & 1) + (f >> j & 1) for j in range(10)]
    for X in prescriptions(i):
        Z = 0
        while True:
            old = Z
            for j,g in enumerate(graph):
                if (X | Z) >> j & 1:
                    continue
                if (g & Z).bit_count() >= weights[j] or (weights[j] == 1 and g.bit_count() == 5):
                    Z |= 1 << j
            if Z == old:
                break
        loss = sum(7 + weights[j] - g.bit_count() for j,g in enumerate(graph) if Z >> j & 1)
        benefit = max(min(Z.bit_count()*r,4*r+D) -
                      max(0, max(r*d,4*r-D) - 2*(r*r//3)) for r in range(3))
        if loss > 18 - s + benefit:
            return False
    return True

tested = 0
kept = Counter()
with open(sys.argv[1]) as rows:
    for line in rows:
        i,n,t,m,f,h = map(int,line.split())
        if n != 10 or h > 106:
            continue
        j,k = m.bit_count() - f.bit_count(), f.bit_count()
        if not any((F,j,k,t) in profiles for F in range(1,8)):
            continue
        tested += 1
        if possible(i,t,m,f):
            kept[j,k,t] += 1
print("Labelled ten rows tested", tested, "survivors by (j,k,t)", dict(kept))
assert tested == 4987 and kept == {(10,0,15):175}
