"""Second proof of the finite projection lemma, using no generator code."""
from itertools import combinations
from collections import Counter
from math import comb
import sys

if not __debug__:
    raise SystemExit('assertions must be enabled')
V = range(35)
bits = [1 << i for i in V]


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask -= b


N = [sum(bits[j] for j in V if min(abs(i-j), 35-abs(i-j)) in {8, 12, 14, 17})
     for i in V]
S = N[0]
for i in V:
    assert N[i].bit_count() == 8 and not N[i] & bits[i]
    for j in range(i):
        assert bool(N[i] & N[j]) != bool(N[i] & bits[j])
level = [0]
while True:
    nxt = [r + bits[i] for r in level for i in range(r.bit_length(), 35)
           if not N[i] & r]
    if not nxt:
        break
    level = nxt
assert all(t.bit_count() == 8 for t in level)
A = [t for t in level if t % 2 == 0]
B = [t for t in level if t % 2]
P = [t for t in A if (t & S).bit_count() == 1]
assert (len(A), len(B), len(P)) == (2592, 768, 750)
print('independence, A, B, P', 8, len(A), len(B), len(P), flush=True)
assert all(t & S for t in A) and all(not N[i] & S for i in indices(S))


def avoidance(family):
    return [sum(1 << k for k,t in enumerate(family) if not bits[i] & t) for i in V]


missA = avoidance(A)
missB = avoidance(B)
missP = avoidance(P)
eligible = {}


def visit(row, pool, price, undone):
    # With a demand, split by its least chosen available element. Once
    # covered, enumerate all remaining subsets, including the empty one.
    if undone:
        options = A[(undone & -undone).bit_length()-1] & pool
    else:
        assert row not in eligible
        eligible[row] = price
        options = pool
    for i in indices(options):
        pool ^= bits[i]
        newprice = price + (N[i] & row).bit_count()
        if newprice <= 7:
            visit(row | bits[i], pool, newprice, undone & missA[i])


visit(0, sum(bits), 0, (1 << len(A))-1)
assert len(eligible) == 4568 and S in eligible
print('eligible by price', sorted(Counter(eligible.values()).items()), flush=True)
data = [int(v) for v in open(sys.argv[1]).read().split()]
assert sorted(eligible) == sorted(data)
print('independent lists agree')
tests = []
for r, cost in eligible.items():
    edges = sum(1 << (35*i+j) for i,j in combinations(indices(r), 2) if N[i] & bits[j])
    assert edges.bit_count() == cost >= (r & ~S).bit_count()
    b = (1 << len(B))-1
    for i in indices(r):
        b &= missB[i]
    assert b
    tests.append((edges, b))
pairs = 0
for k,(e,b) in enumerate(tests):
    for j in range(k+1):
        f, c = tests[j]
        if not b & c:
            assert (e | f).bit_count() >= 8
        pairs += 1
print('all unordered pairs with repetitions', pairs, flush=True)
# The cheapest eligible price for each outside part suffices.
cheapest = {}
for r, price in eligible.items():
    out = r & ~S
    cheapest[out] = min(cheapest.get(out, 8), price)
parts = [~missP[i] for i in indices(S)]
exceptional = examined = 0


def losses(U, start, size, left):
    global exceptional, examined
    examined += 1
    if size < 7:
        for i in range(start, 35):
            losses(U | bits[i], i+1, size+1, left & missP[i])
    remain = 0
    for p in parts:
        if p & left:
            remain += 1
            if remain >= 8-size:
                return
    exceptional += 1
    outside = U & ~S
    sub = outside
    while True:
        if sub in cheapest:
            extra = sum((N[i] & S & ~U).bit_count() for i in indices(outside ^ sub))
            assert size - sub.bit_count() + cheapest[sub] + extra >= 8-remain
        if not sub:
            return
        sub = (sub-1) & outside


losses(0, 0, 0, (1 << len(P))-1)
assert examined == sum(comb(35, k) for k in range(8))
print('loss sets, nonautomatic', examined, exceptional)
