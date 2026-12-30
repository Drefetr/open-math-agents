"""Replay the shared-witness example with a guard covering X."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
import guard as h

h.profile()
h.run(21, True)
g, A, B, H0, Q, blocks, su, sx = h.build(21, True)
V = (1 << len(g)) - 1
p = h.mask(15)
D = V ^ ((1 << 15) - 1)
U = B | H0
W = D & ~(A | U | Q | p)
X = 0
for i in h.members(U):
    X |= W & g[i]
c, d, e = blocks[2]
S6, S0, S12 = c | su | h.mask(17), h.mask(16), d
assert S6 | S0 | S12 == X and S6 + S0 + S12 == X
assert all(h.independent(g, s) for s in (S6 | A, S0, S12 | Q))
assert W ^ X == sum(map(sum, blocks[:2])) | e
assert all(g[b] & g[i] & D for b in h.members(B) for i in h.members(H0 | p))
assert h.safe(g, V, U)
for b in h.members(B):
    for i in h.members(H0 | p):
        assert g[b] & g[i] & D  # completion adds nothing
F, groups, _ = h.GUARD
out = h.output(g, D, [A, B, H0 | p, Q, S0, S6, S12],
               (F, (*groups[:4], 9, 1 << 6, h.mask(12, 14)), None))
value = h.cap(out)
assert value <= 51
print("X = beta", X.bit_count(), "W0", (W ^ X).bit_count(),
      "g = g_star", U.bit_count(), "output", value, "marks", h.audit(out, V))
