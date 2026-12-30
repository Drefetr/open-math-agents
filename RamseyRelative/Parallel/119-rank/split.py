"""Run python -B split.py [m extra] with obstruction.py beside this file."""
from itertools import combinations
import obstruction as o
from guard import GUARD, audit, edge, independent, mask, members, output, price, safe, subsets

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

F, groups, _ = GUARD
guards = [64, 9, 20480]
ind = [s for s in subsets(32767) if independent(F, s)]
for guard in guards:
    rows = []
    for endpoint in (4, 2):
        possible = []
        for hits in range(16):
            banned = guard
            for i in range(4):
                if (hits | endpoint) & (1 << i):
                    banned |= groups[i]
            k = max(s.bit_count() for s in ind if not s & banned)
            roots = (4 if hits & 8 else 6 - (hits & 3).bit_count())
            if hits & 4:
                roots = min(4, roots - 1)
            assert k <= roots
            if k == roots:
                assert k <= (4 if endpoint == 4 else 5)
                possible.append(hits)
        rows.append(possible)
    print("mask", guard, "p", rows[0], "b", rows[1])

# Replace Z_i h_i by Z_i d_i h_i with a distinct spare H point each time.
G = o.G.copy()
Z, B, H, p = o.Z, o.B, o.H0, o.p
new = list(range(len(G), len(G) + 3))
G.extend([0] * 3)
V = (1 << len(G)) - 1
D = V ^ 32767
for z, h, d in zip(Z, o.special, new):
    assert G[z] & mask(h)
    G[z] ^= mask(h)
    G[h] ^= mask(z)
    edge(G, z, d)
    edge(G, h, d)
    assert G[z] & G[h] & D & mask(d)
    assert not G[z] & G[d] and not G[h] & G[d]
    assert safe(G, D, mask(z, h))
assert all(G[j] & mask(h) and not G[j] & G[h]
           for j, h in zip(o.bill + new, H))
marks = audit(G, V)
i = price(G, o.x, o.u, (mask(o.l), mask(o.y, p)))
j = price(G, o.y, o.v, (mask(o.u), mask(o.w)))
k = price(G, o.w, o.l, (mask(o.v), mask(o.x)))
assert [r.bit_count() for r in (i, j, k, j | k)] == [10, 9, 9, 15]
assert safe(G, D, o.E) and safe(G, V, o.E | mask(o.y, o.l, o.v))
X = o.X + new
assert all(G[t] & mask(*o.U) for t in X)
assert independent(G, mask(*B, *H, p))
assert all(G[b] & G[h] & D for b in B for h in [p] + H)
assert all(G[p] & G[b] & D == mask(*Z) for b in B)
classes = [mask(*o.A), mask(*B), mask(p, *H), mask(*o.Q),
           mask(*o.S6), mask(*o.S0, *new), mask(*o.S12)]
J = output(G, D, classes, (F, (*groups[:4], *guards), None))
assert safe(J, V, o.violation)
b = B[0]
assert J[p] & J[b] == mask(*Z)
assert all(not J[z] & J[e] for z in Z for e in [p, b])
# Max possible size of a C-set with one specified witness.
P = mask(*o.A, *o.Q, *X, *o.U) & ~mask(b)
caps = []
for z in Z:
    bare = mask(*(t for t in members(J[z]) if not J[t] & J[z]))
    caps.append(o.r + (P & ~bare).bit_count() + 6)
assert max(caps) < o.C
print("modified order", len(G), "cap", o.C, "C-set bounds", *caps)
values = []
for sz in range(len(Z)+1):
    for erase_p in combinations(Z, sz):
        edited = J.copy()
        for z in Z:
            e = p if z in erase_p else b
            edited[z] ^= mask(e)
            edited[e] ^= mask(z)
        assert not edited[b] & edited[p]
        edge(edited, p, b)
        assert not safe(edited, V, o.violation)
        assert safe(edited, V, o.violation ^ mask(p))
        values.append(audit(edited, V))
assert len(set(values)) == 1 and values[0] < marks
print("splits", len(values), "marks", marks, "to", values[0], "attained", o.C)
