"""Build the local certificates. Nothing here is trusted by check.py."""
from itertools import product
from json import dumps

edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
         (0, 5), (5, 6), (6, 7), (7, 8), (8, 0)]
fail, omit = [None]*512, [None]*10
for bits in product(range(2), repeat=9):
    mask = sum(b << j for j, b in enumerate(bits))
    bad = [i for i, (u, v) in enumerate(edges) if bits[u] == bits[v] == i % 2]
    fail[mask] = bad[0]
    if len(bad) == 1:
        omit[bad[0]] = mask

# Triangle toy. Bits 0..3 are p_x, p_y, y_{axy}, p_a.
def free(vertices):
    return 2 not in vertices or len(vertices) == 1

chosen = []
for p in range(15):
    allowed = [i for i in range(4) if p >> i & 1]
    candidates = [[i for i in allowed if m >> i & 1] for m in range(16)]
    chosen.append(max(filter(free, candidates), key=len))

print(dumps(dict(failed=fail, removable=omit, toy_sets=chosen)))
