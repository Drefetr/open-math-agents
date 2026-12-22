"""Exact arithmetic for H39-E125. Optional argument is Round 17 Populations.csv."""

import csv
import hashlib
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable Python assertions")

populations = {
    41: (7, 9, 8, 3, 0),
    51: (6, 12, 5, 4, 0),
    52: (7, 10, 6, 4, 0),
    53: (8, 8, 7, 4, 0),
    54: (9, 6, 8, 4, 0),
    62: (7, 11, 4, 5, 0),
    63: (8, 9, 5, 5, 0),
    64: (9, 7, 6, 5, 0),
}
source = Path(__file__).resolve().parents[2] / 'critical_transfer/round17/Populations.csv'
if len(sys.argv) > 1:
    source = Path(sys.argv[1])
    assert source.is_file()
if source.is_file():
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    assert digest == "cd20d1fae46118d4e1e0808f7a616aecf373d9e7d1eb5d339201e261ec38adb7"
    with source.open() as file:
        rd = csv.reader(file)
        assert next(rd) == 'edges,id,n8,n9,n10,n11,n12'.split(',')
        rows = [tuple(map(int, row)) for row in rd if row[0] == "125"]
    assert sorted(rows) == [(125, i, *p) for i, p in sorted(populations.items())]
    print("Round 17 populations verified against pinned file")
else:
    print("Using embedded Round 17 populations as inputs")

# Bound on the number of switches initiated at positions on a long cycle.
for length in range(7, 12, 2):
    assert 2 * length <= 7 * (length - 5)

# Use the unexpanded charge bound. Count cycle positions directly.
# Set L=Z=0 to maximize the available margin at each (s,r) after
# checking the change for each additional unit in either parameter.
def margin(m, s, r, L, Z):
    b = 5 * (27 + s) + L + Z - 125
    needed_twice = 2 * (b + 3 * (b - r) - 2 * Z) - 7 * L
    return 2 * (m + 10 * s) - needed_twice

options = []
for idx, (n8, n9, n10, n11, n12) in populations.items():
    assert n12 == 0 and 6 <= n8 <= 9
    assert sum(populations[idx]) == 27
    assert sum(d * count for d, count in enumerate(populations[idx], 8)) == 250
    for two10 in range(n10 + 1):
        for two11 in range(n11 + 1):
            s = two10 + two11
            m = n9 + n10 + n11 - s
            G = n10 - two10 + 2 * (n11 - two11)
            assert m + G <= 34 - 2 * s
            for r in range(min(G, 10 * s) + 1):
                bound = margin(m, s, r, 0, 0)
                assert margin(m, s, r, 1, 0) == bound - 1
                assert margin(m, s, r, 0, 1) == bound - 4
                if bound >= 0:
                    assert bound == 0  # Therefore L=Z=0.
                    options.append((idx, m, s, r, G))
assert sorted(options) == [(51, 20, 1, 10, 11), (51, 20, 1, 10, 12)]
print("All possible minimizing tuples (ID,m,s,r,G)", options)

for idx, m, s, r, G in options:
    b = 5 * (27 + s) - 125
    assert r == 10 * s == 10 and b == 15
    # Distinct reversals with at least one gain. Bound the number
    # with exactly one, then use the capacity per gaining centre.
    for singleton in range(r + 1):
        if singleton + 2 * (r - singleton) > G:
            continue
        assert singleton >= 8
        gain_capacity = 11 - 9
        distinct = (singleton + gain_capacity - 1) // gain_capacity
        assert distinct * (5 - 2) > 2 * (b - r)
print("H39-E125: zero surviving tuples")

# Independent enumeration for H39-T128. B is excess length at the
# two-cycle stars. Taking L=B and Z=0 in the original charge bound
# minimizes the required margin since 8-7=1 and 8-4=4 are positive.
options28 = set()
for M in range(112, 129):
    E = 2 * M - 224
    for s in range(29):
        for B in range(0, 2 * s + 1, 2):
            b0 = 140 - M + 5 * s + B
            for m in range(29 - s):
                for G in range(min(E - 2 * s - B - m, 4 * m) + 1):
                    for w in range(min(m, G // 4) + 1):
                        for r in range(min(10 * s + B, G - w) + 1):
                            slots = m + w + 10 * s + B
                            if 8 * b0 - 6 * r - 7 * B <= 2 * slots:
                                options28.add((M, s, B, m, G, w, r))
assert options28 == {(128, 2, 0, 8-w, 20+w, w, 20) for w in range(3)}
for M, s, B, m, G, w, r in options28:
    assert (2 * M - 224) - m - G == 2 * s
    assert r == G - w
    assert m < r
print("H39-T128: zero triangle-equality tuples for M <= 128")
