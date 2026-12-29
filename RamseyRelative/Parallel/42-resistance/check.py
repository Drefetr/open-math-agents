"""Exhaustive verifier for the order-35 switch, independent of discovery."""
from itertools import combinations

V = range(35)
X = {0, 1, 2, 4, 5, 6, 7, 11}
Y = {18, 19, 21, 22, 23, 24, 25, 28}
N = [{(i + d) % 35 for d in (-17, -14, -12, -8, 8, 12, 14, 17)}
     for i in V]

def check(condition):
    if not condition:
        raise ValueError("switch verification failed")

def edges(s):
    return [(i, j) for i, j in combinations(sorted(s), 2) if i in N[j]]

for i, j in combinations(V, 2):
    check((i in N[j]) == (j in N[i]))
    check(bool(N[i] & N[j]) == (j not in N[i]))
for i in V:
    check(i not in N[i] and len(N[i]) == 8)
check(X.isdisjoint(Y) and not edges(X) and not edges(Y))
for s in (X, Y):
    check(all(i in s or N[i] & s for i in V))

# Grow independent sets by cardinality. Each child has a unique
# predecessor obtained by removing its largest label.
tops = [()]
counts = []
while tops:
    counts.append(len(tops))
    last = tops
    tops = [s + (i,) for s in last
            for i in range(s[-1]+1 if s else 0, 35) if N[i].isdisjoint(s)]
print("independent counts by size", counts)
check(len(counts) == 9)
tops = [set(t) for t in last]
check(X in tops and Y in tops and all(t & (X | Y) for t in tops))
for t in tops:
    check({i for i in V if N[i].isdisjoint(t)} == t)
pure = [[t for t in tops if t.isdisjoint(s)] for s in (Y, X)]
print("state counts", *(len(p) for p in pure))

# One bit per top, set iff that top survives selecting i.
def masks(p):
    return [sum(1 << j for j, t in enumerate(p) if i not in t) for i in V]

m0, m1 = map(masks, pure)
neighbours = [sum(1 << j for j in s) for s in N]
stats = [[0]*4 for _ in range(5)]
forced = [[[0]*3 for _ in range(2)] for _ in range(3)]

def visit(start, r, e, x, y, a, b):
    # r is the chosen label mask, e its edge count, x,y its list
    # intersection sizes. a,b record all surviving pure tops.
    kind = int(bool(a)) + 2*int(bool(b))
    stats[e][kind] += 1
    check(kind)
    if e <= 2:
        if e + x <= 2:
            check(a)
            forced[e][0][x] += 1
        if e + y <= 2:
            check(b)
            forced[e][1][y] += 1
    for i in range(start, 35):
        f = e + (r & neighbours[i]).bit_count()
        if f <= 4:
            visit(i+1, r | (1 << i), f, x+(i in X), y+(i in Y),
                  a & m0[i], b & m1[i])

visit(0, 0, 0, 0, 0, (1 << len(pure[0]))-1, (1 << len(pure[1]))-1)
for e, row in enumerate(stats):
    print("edges", e, "neither/only0/only1/both", row, "total", sum(row))
    if e <= 2:
        print("forced X, Y by intersection size", *[a[:3-e] for a in forced[e]])

h = {0, 1, 3, 4, 6, 10, 19, 23, 25, 29}
check(len(edges(h)) == 5 and all(h & t for p in pure for t in p))
print("pure price 5", sorted(h), edges(h))

r = {0, 3, 4, 7, 9, 13, 29, 33}
check(not edges(r) and r & X == {0, 4, 7} and all(r & t for t in pure[0]))
print("state 0 hit with X cost 3", sorted(r), sorted(r & X))

# The listed completions meet the unreserved indices in a partition.
# The number before each tuple is the desired state.
parts = [
    (0, (0, 1, 2, 3, 4, 5, 6, 7)),
    (0, (1, 2, 4, 5, 6, 7, 8, 11)),
    (0, (0, 2, 4, 5, 6, 7, 9, 11)),
    (0, (0, 1, 4, 5, 6, 7, 10, 11)),
    (0, (1, 2, 5, 6, 7, 11, 12, 31)),
    (0, (0, 2, 4, 6, 7, 11, 13, 26)),
    (0, (1, 5, 7, 11, 14, 16, 20, 27)),
    (1, (15, 17, 18, 19, 21, 22, 24, 28)),
    (0, (0, 1, 4, 29, 30, 32, 33, 34)),
]
outside = set(V) - (X | Y)
covered = set()
for bit, data in parts:
    t = set(data)
    s = t & outside
    check(t in pure[bit] and s and not covered & s)
    covered.update(s)
    print("protected", sorted(s), "state", bit, "completion", sorted(t))
check(covered == outside and len(covered) == 19)
for state, forbidden in zip(pure, (Y, X)):
    check(set.union(*state) == set(V) - forbidden)
print("pure supports cover each permitted index")

# Full two-pentagon spoke formulas, including both inversions.
for flip in (0, 1):
    clauses = []
    for c, cycle in enumerate(((0, 1, 2, 3, 4), (0, 5, 6, 7, 8))):
        for j, x in enumerate(cycle):
            clauses.append((x, cycle[(j+1) % 5], (j+c+flip) % 2))
    failures = [0]*10
    for r in range(1 << 9):
        bad = [i for i, (x, y, b) in enumerate(clauses)
               if (r >> x) & 1 == b == (r >> y) & 1]
        check(bad)
        if len(bad) == 1:
            failures[bad[0]] += 1
    check(all(failures))
    print("inversion", flip, "single-clause solutions", failures)

# Regression for 31 Two, distinct from the proof on 35 labels.
old = set(range(13))
old_x, old_y = set(range(6, 13, 2)), set(range(7, 12, 2))
def old_edges(a):
    return [(i, j) for i, j in combinations(sorted(a), 2)
            if j-i in (1, 5, 8, 12)]

old_tops = [set(t) for t in combinations(old, 4) if not old_edges(t)]
check(all(old_edges(t) for t in combinations(old, 5)))
old_hit = {1, 4, 7, 8, 10, 11}
check(old_edges(old_hit) == [(7, 8), (10, 11)])
old_pure = [t for t in old_tops if not t & old_x or not t & old_y]
check(all(t & old_hit for t in old_pure))
print("old switch", len(old_pure), "pure tops hit with", old_edges(old_hit))
