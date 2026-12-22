"""Test edge precolourings at a nine.
Only the Python standard library is needed. Run from this directory.
"""
from itertools import combinations
from itertools import combinations_with_replacement
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def links():
    V=range(9)
    g=[0]*9
    def rec(i):
        if i==8:
            if g[i].bit_count()!=d[i]:return
            if any(sum((g[x]&m).bit_count() if m>>x&1 else (g[x]&~m).bit_count()
                       for x in V)<4 for m in range(256)):return
            yield tuple(g)
            return
        need=d[i]-g[i].bit_count()
        if need<0:return
        L=[j for j in range(i+1,9)if g[j].bit_count()<d[j] and not(g[i]&g[j])]
        for subset in combinations(L,need):
            if any(d[j]==d[j-1] and g[j]==g[j-1] and j-1 not in subset
                   for j in subset if j>i+1):continue
            if any(d[j]>g[j].bit_count()+(j in subset)+7-i for j in range(i+1,9)):continue
            for j in subset:
                g[i]|=1<<j
                g[j]|=1<<i
            yield from rec(i+1)
            for j in subset:
                g[i]^=1<<j
                g[j]^=1<<i
    for d in combinations_with_replacement(range(2,5),9):
        if sum(d)%2==0:yield from rec(0)

def precolours(g):
    """Find X and a precolouring which always permits the nine spokes."""
    vertices = range(9)
    edges = [(x, y) for x, y in combinations(vertices, 2) if g[x] >> y & 1]
    t = len(edges)
    assert t <= 16
    # One bit per assignment of colours to the t edges.
    full = (1 << (1 << t)) - 1
    colours = []
    for j in range(t):
        width = 1 << j
        zero = full // ((1 << width) + 1)
        colours.append((zero, full ^ zero))
    possible = 0
    for spokes in range(512):
        permits = full
        for j, (a, b) in enumerate(edges):
            if (spokes >> a & 1) == (spokes >> b & 1):
                permits &= colours[j][1 - (spokes >> a & 1)]
        possible |= permits
    left = set(vertices)
    for size in (3, 4):
        for X in combinations(vertices, size):
            if sum(8 - g[x].bit_count() for x in X) > 21:
                continue
            others = set(vertices).difference(X)
            component = {min(others)}
            while True:
                more = {x for x in others if any(g[x] >> y & 1 for y in component)}
                if more <= component:
                    break
                component.update(more)
            if component != others or not (left & others):
                continue
            extensions = [full]
            for j, (a, b) in enumerate(edges):
                if a in X and b in X:
                    extensions = [m & c for m in extensions for c in colours[j]]
            if any(m and m & ~possible == 0 for m in extensions):
                for x in sorted(left & others):
                    yield x, size
                left.difference_update(others)
    assert not left, (g, left)


counts = Counter()
sizes = Counter()
for g in links():
    sizes[sum(map(int.bit_count, g)) // 2] += 1
    for u, size in precolours(g):
        counts[size] += 1
print("Nine-links by edge count", sorted(sizes.items()))
print("Nine-link positions by size of X", sorted(counts.items()))
assert sum(counts.values()) == 511 * 9
