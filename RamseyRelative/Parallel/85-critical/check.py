"""Actual small contact model, independent of the first-failure order bounds."""

from functools import cache
from itertools import product

# The A vertices are 0 and five pentagons on consecutive blocks of five.
# A column describes one cell. 0 in the array means no spoke.
COLORS = (
    (0, 2, 0, 2, 3, 1, 3, 1),
    (0, 0, 0, 0, 0, 3, 1, 2),
    (0, 2, 1, 3, 0, 0, 0, 0),
    (1, 1, 2, 2, 0, 3, 3, 0),
)
LABELS = [(i, j) for i in range(8) for j in range(2 if i < 6 else 1)]
N = len(LABELS)
A, B = range(26), range(26, 48)
Z = range(48, 48 + N)
rows = []
for i, j in LABELS:
    a = {0} | {5 * k + line[i] for k, line in enumerate(COLORS) if line[i]}
    b = {26 + 2 * k + ((i >> k) & 1) for k in range(3)}
    if i < 6:
        b.add(32 + 2 * i + j)
    rows.append((a, b))

adj = [0] * (48 + N)
edges = []


def mask(vertices):
    return sum(1 << v for v in vertices)


def add(x, y):
    assert x != y and not (adj[x] >> y & 1)
    adj[x] |= 1 << y
    adj[y] |= 1 << x
    edges.append((x, y))


for i in range(1, 26, 5):
    for j in range(5):
        add(i + j, i + (j + 1) % 5)
for i in range(26, 48, 2):
    add(i, i + 1)
internal = edges.copy()
for z, (a, b) in zip(Z, rows):
    for u in sorted(a | b):
        add(z, u)
assert not any(adj[x] & adj[y] for x, y in edges)


def independent(t):
    return all(not (t >> x & 1 and t >> y & 1) for x, y in edges)


# Branch on a vertex to obtain an actual optimum of any remaining shore.
@cache
def best(s):
    if not s:
        return 0
    bit = s & -s
    v = bit.bit_length() - 1
    return max(best(s ^ bit), bit | best((s ^ bit) & ~adj[v]), key=int.bit_count)


def opt(s):
    return best(s).bit_count()


assert opt(mask(A)) == opt(mask(B)) == 11
# Each internal edge deletion gains one on its own component. Check by
# explicit sets with both ends on that component and tops elsewhere.
for u, v in internal:
    domain = (mask(A) | mask(B)) & ~(adj[u] | adj[v])
    witness = best(domain) | (1 << u) | (1 << v)
    assert witness.bit_count() == 23
    assert independent(witness ^ (1 << u)) and independent(witness ^ (1 << v))

counts = {}
min_size = {}
symbolic_a = {}
wide = 0
for y in range(1 << N):
    labels = [i for i in range(N) if y >> i & 1]
    sites = y << 48
    taken = 0
    for z in labels:
        taken |= adj[48 + z]
    ra, rb = mask(A) & ~taken, mask(B) & ~taken
    fa, fb = 11 - opt(ra), 11 - opt(rb)

    # Independent symbolic check by the cells and the five-cycle rule.
    cells = {LABELS[x][0] for x in labels}
    rainbow = sum({1, 2, 3} <= {line[i] for i in cells} for line in COLORS)
    mixed = sum(len({i >> k & 1 for i in cells}) == 2 for k in range(3))
    ca, cb = bool(y) + rainbow, mixed + len(labels) - len(cells)
    assert (fa, fb) == (ca, cb)
    assert ca + cb >= len(labels)
    assert fa + fb >= len(labels)
    if fa == 1:
        wide = max(wide, len(labels))
    # Independently compute minimum A witness sizes by the cycle colors.
    # Restoring a single contact matters precisely when its color disappears
    # from a full 1,2,3 triple, or the common point becomes available.
    if ca + cb == len(labels):
        if len(labels) == 1:
            symbolic_a[0, labels[0], 0] = 1
        for k, line in enumerate(COLORS):
            values = [line[LABELS[x][0]] for x in labels]
            if {1, 2, 3} <= set(values):
                for x, c in zip(labels, values):
                    if c and values.count(c) == 1:
                        key = (0, x, 5 * k + c)
                        symbolic_a[key] = min(symbolic_a.get(key, N), len(labels))
    if fa + fb != len(labels):
        continue
    for x in labels:
        for side, residual, other in [(0, ra, rb), (1, rb, ra)]:
            for u in rows[x][side]:
                if adj[u] & sites != 1 << (48 + x):
                    continue
                trace = best(residual & ~adj[u]) | best(other) | sites | (1 << u)
                if trace.bit_count() != 23:
                    continue
                # This vertex set has just the intended edge.
                assert independent(trace ^ (1 << u))
                assert independent(trace ^ (1 << (48 + x)))
                e = (side, x, u)
                min_size[e] = min(min_size.get(e, N), len(labels))

assert symbolic_a == {k: v for k, v in min_size.items() if k[0] == 0}
for side in (0, 1):
    for x in range(N):
        for u in rows[x][side]:
            k = min_size[side, x, u]
            counts[side, k] = counts.get((side, k), 0) + 1
            if side == 1:
                assert k == 2

# Second check of pair lifts, by the actual 2^11 B tops.
tops = [mask(26 + 2 * i + j for i, j in enumerate(bits))
        for bits in product((0, 1), repeat=11)]
for x, (_, b) in enumerate(rows):
    for u in b:
        assert any(t & mask(b) == 1 << u and any(
            y != x and not t & mask(c) for y, (_, c) in enumerate(rows))
                   for t in tops)

# Cells 0,1,2,4 induce a bipartite conflict graph on eight labels.
for group in ((0, 1), (2, 4)):
    union = set().union(*(rows[x][0] for x in range(N) if LABELS[x][0] in group))
    assert independent(mask(union))
assert wide == 8
assert counts == {(0, 1): 14, (0, 4): 31, (1, 2): 54}
print("labels", N, "subsets", 1 << N, "edges", len(edges), "max avoided", wide)
print("contacts by (shore 0=A or 1=B, minimum witness size)", sorted(counts.items()))
