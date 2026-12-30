"""Run with python -B pay.py [m extra]. Imports the local obstruction replay."""
from itertools import product

import obstruction as o
from guard import audit, edge, independent, mask, safe, subsets

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Lower orders quoted in 111-synthesis/Additional.txt. Check only arithmetic.
orders = (66, 73, 81, 91, 97, 105, 109, 121, 125, 129, 150, 159, 163, 176,
          180, 193, 200, 210, 220, 224, 228, 233, 238, 243, 249, 255, 264,
          270, 277, 287, 297, 301)
assert all(n >= 7*c - 25 for c, n in enumerate(orders, 13))
assert orders[31-13] >= 7*31
print("order arithmetic 13..43 and step 31 OK")

# H is hit. Compare the compatible site count to the available root
# count after dropping the only selected H point.
for hit_q in (0, 1):
    row = []
    for hit_b, hit_a in product((0, 1), repeat=2):
        banned = 3840 | (28672*hit_q) | (52*hit_b) | (192*hit_a)
        k = max(s.bit_count() for s in subsets(32767 ^ banned) if independent(o.F, s))
        roots = 4 if hit_q else 6 - hit_a - hit_b
        assert k + 1 <= roots
        row.append(k)
    print("H hit, Q hit", hit_q, "maxima", *row)

# o.out already contains the fifteen sites. All witness tests ignore them.
g = o.out.copy()
p, D = o.p, o.D
H = o.H0 + [p]
assert g[p] & D == mask(*o.Z)
for z in o.Z:
    for h in o.H0:
        assert g[z] & mask(h) and not g[z] & g[h] & D
    g[p] ^= mask(z)
    g[z] ^= mask(p)
assert not g[p] & D
pairs = [(b, h) for b in o.B for h in H
         if not g[b] & mask(h) and not g[b] & g[h] & D]
assert set(pairs) == {(b, p) for b in o.B}
for b, h in pairs:
    edge(g, b, h)
assert all(not g[b] & g[h] for b, h in pairs)
assert not safe(g, o.V, o.violation)
lower = o.violation ^ mask(p)
assert lower.bit_count() == o.C and safe(g, o.V, lower)
after = audit(g, o.V)
assert after == audit(o.out, o.V) < o.marks
print("erased", len(o.Z), "completed", len(pairs), "marks", after,
      "attained", lower.bit_count(), "old violation blocked")

# Independent repair directly on the original host.
direct = o.G.copy()
assert direct[p] & direct[o.v] == mask(o.w)
assert direct[p] & direct[o.w] == mask(o.v)
direct[p] ^= mask(o.v)
direct[o.v] ^= mask(p)
assert not direct[p] & direct[o.w]
direct_marks = audit(direct, o.V)
assert direct_marks == o.marks - 2
assert safe(direct, o.V, o.E | mask(o.y, o.l, o.v))
print("direct repair marks", direct_marks, "attained", o.C)
