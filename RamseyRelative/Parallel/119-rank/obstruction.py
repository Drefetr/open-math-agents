"""Local obstruction to the Conversion edits. Python 3.10+, standard library."""
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import GUARD, audit, edge, independent, mask, members, output, price, safe

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

m, extra = map(int, sys.argv[1:] or ["10", "0"])
assert m >= 10 and extra >= 0
G = []


def new(n):
    start = len(G)
    G.extend([0] * n)
    return list(range(start, len(G)))


def join(left, right):
    for i in left:
        for j in right:
            assert i != j and not G[i] & mask(j)
            edge(G, i, j)


def cycle(C):
    for i, j in zip(C, C[1:] + C[:1]):
        join([i], [j])


def bare(i, j):
    return bool(G[i] & mask(j)) and not G[i] & G[j]


roots = new(6)
x, u, y, v, w, l = roots
a, = new(1)
Y, L = new(4), new(4)
p, = new(1)
cycle(roots)
join([a], roots)
join(Y, [y, v, w])
join(L, [v, w, l])
join([p], [u, v, w])
A, B, Q = new(m), new(m), new(4)
join(A, [u, y])
join(B, [x, l])
join(Q, [u, x])
join(Q[1:], [y, l])
su, sx = new(2)
join([u], [su])
join([x], [sx])
join([Q[0]], [A[0], B[0]])
join(Q[:2], [su, sx])


Z = new(3)
colours = [[su, sx] + Z, [], []]  # 6, 0, 12
block_colours = [[], [], []]
triangles = []
for owner in [a] + Y + L:
    rim = new(8)
    cycle(rim)
    join([owner], rim)
    col = [2, 1, 0, 2, 1, 0, 1, 0]
    for i, j in enumerate(rim):
        block_colours[col[i]].append(j)
    for i in range(4):
        j, k = rim[i], rim[i + 4]
        t, = new(1)
        cycle([j, k, t])
        triangles.append([j, k, t])
        block_colours[3 - col[i] - col[i + 4]].append(t)
    assert not any(independent(G, mask(*S)) for S in combinations(rim, 4))
for i, part in enumerate(block_colours):
    join(part, [A[i], Q[i + 1], Z[i]])
core = sum(block_colours, [])
special = []
protected = set()


def ico(top, bottom, palette):
    # Positions 10 and 0 represent the given classes. Retain existing
    # edges across these two classes, without filling their nonedges.
    parts = []
    for i, colour in enumerate(palette):
        if i in (0, 10):
            parts.append(bottom if i == 0 else top)
        else:
            point = new(1)
            parts.append(point)
            (special if colour == 3 else colours[colour]).extend(point)
    pairs = []
    for i in range(5):
        j = (i + 1) % 5
        pairs.extend([(10, i), (11, i+5), (i, j), (i+5, j+5), (i, i+5), (i, j+5)])
    for i, j in pairs:
        if (i, j) != (10, 0):
            join(parts[i], parts[j])
    for t in top:
        for s in bottom:
            if not G[t] & mask(s):
                continue
            copy = mask(t, s, *(P[0] for k, P in enumerate(parts) if k not in (0, 10)))
            for z in members(copy):
                link = G[z] & copy
                assert link.bit_count() == 5
                assert all((link & G[r]).bit_count() == 2 for r in members(link))
            protected.add(tuple(sorted((s, t))))
    return parts


for left, right in combinations(block_colours, 2):
    ico(left, right, [4, 0, 1, 0, 1, 0, 2, 3, 2, 3, 4, 1])
path_parts = ico([Q[0]], [su, sx], [0, 1, 0, 1, 3, 1, 3, 2, 3, 2, 2, 0])
witnesses = path_parts[1] + path_parts[4]
pentagons = []
for _ in range(extra):
    pent = new(5)
    cycle(pent)
    for s, colour in zip(pent, [0, 1, 0, 1, 2]):
        block_colours[colour].append(s)
        join([s], [A[colour], Q[colour + 1], Z[colour]])
    pentagons.append(pent)
W0 = sum(block_colours, [])
X = sum(colours, [])
bill = A + Q + X
H0 = new(len(bill)) + special
U = B + H0
join(H0, [v, w])
join(Z, U + [p])
for j, h in zip(bill, H0):
    if j not in Z:
        join([j], [h])
assert all(bare(j, h) for j, h in zip(bill, H0))

V = (1 << len(G)) - 1
marks = audit(G, V)
i = price(G, x, u, (mask(l), mask(y, p)))
j = price(G, y, v, (mask(u), mask(w)))
k = price(G, w, l, (mask(v), mask(x)))
D = V & ~(j | k)
R = D & ~i
assert j | k == (1 << 15) - 1
assert [m.bit_count() for m in (i, j, k, i | j | k)] == [10, 9, 9, 20]
assert bare(u, p) and safe(G, V, mask(*roots))
assert G[x] & G[u] & D == mask(*Q)
assert G[v] & G[w] & D == mask(p, *H0)
assert G[u] & G[y] & R == mask(*A)
assert G[x] & G[l] & R == mask(*B)
assert R == mask(*A, *U, *W0, *X)
assert len(set(X)) == len(X)
assert all(G[s] & mask(*U) for s in X)
assert independent(G, mask(*U, p))
assert all(not G[s] & mask(*U, p) for s in W0)
assert all(bare(z, s) for z in Z for s in U + [p])
assert all(bare(Z[t], s) for t, part in enumerate(block_colours) for s in part)
assert all(G[s] & mask(*A) and G[s] & mask(*Q) for s in W0)
for start, middle, root, partner in [(A[0], su, u, y), (B[0], sx, x, l)]:
    path = [start, Q[0], middle, Q[1]]
    assert G[root] & mask(*path) == mask(*path)
    assert G[partner] & mask(*path) == mask(start, Q[1])
    assert all(G[s] & mask(t) for s, t in zip(path, path[1:]))
    assert G[Q[0]] & G[middle] & D == mask(*witnesses)

assert all((s, t) in protected for s, t in combinations(sorted(core), 2) if G[s] & mask(t))
assert all(tuple(sorted((Q[0], s))) in protected for s in (su, sx))
assert all(bare(s, A[i]) and bare(s, Q[i+1]) for i, part in enumerate(block_colours)
           for s in part)
for pent in pentagons:
    assert all(bare(s, t) for s, t in zip(pent, pent[1:] + pent[:1]))
S6, S0, S12 = colours
assert independent(G, mask(*A, *S6))
assert independent(G, mask(*S0))
assert independent(G, mask(*Q, *S12))
r, g = 2 * (len(triangles) + extra), len(U)
C = r + g + 4
E = mask(p, *U, *(s for tri in triangles for s in tri[:2]),
         *(s for pent in pentagons for s in pent[0:3:2]))
assert r == 72 + 2 * extra and g == 2*m + 49
assert len(G) == 213 + 3*m + 5*extra and C == 125 + 2*m + 2*extra
assert all(G[s] & mask(*A) and G[s] & mask(*Q) for s in W0)
assert safe(G, D, E)
assert safe(G, V, E | mask(y, l, v))
F, groups, _ = GUARD
out = output(G, D, [mask(*A), mask(*B), mask(p, *H0), mask(*Q),
                    mask(*S6), mask(*S0), mask(*S12)],
             (F, (*groups[:4], 1 << 6, 9, mask(12, 14)), None))
violation = E | mask(0, 3, 6, 12)
assert violation.bit_count() == C + 1 and safe(out, V, violation)
print("order", len(G), "prices", i.bit_count(), j.bit_count(), k.bit_count())
print("W0", len(W0), "X = beta", len(X), "r", r, "g = g_star", g, "cap", C)
cross = sum(not (G[s] & G[t] & D) for s in W0 for t in U)
assert cross == 0
print("protected edges", len(protected), "legal cross pairs", cross, "witness size", C + 1)
print("marks", marks, "to", audit(out, V))
