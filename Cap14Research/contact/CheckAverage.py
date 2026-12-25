"""Exact replay of the small-support scalar bound and its necessity.

Only the Python standard library is used. Run from the repository root.
The aggregate histogram is deliberately NOT asserted to be a graph.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions for the certificate checks")
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ReplayCap14Direct import check_line, cut_types, literal, rows, terms
from ProbeActiveScalarExamples import circulant, graph, tripartite_pure


def row_totals(n, s, row, individual=8, aggregate=16):
    lo, width, debt, high, roots, rev, energy, first, bare, mark, ac, ic = row
    assert s >= lo and n >= s and min(roots, rev, energy, first) >= 0
    return s * ac + (n-s) * ic - roots*(3*individual + 4*(n-85)*s) - energy*aggregate


def prices():
    source = (ROOT / "GeneralCap14SmallPrices.lean").read_text(encoding="utf8")
    coefficients = re.search(r"⟨s,([0-9,]+),inactivePrice s⟩", source)
    *weights, ac = map(int, coefficients.group(1).split(","))
    assert weights[:3] == [364, 1092, 1274]
    assert min(weights[3:7]) >= 0
    start, step = map(int, re.search(r"Int := (\d+) - (\d+)\*\(s : Int\)", source).groups())
    table = {}
    for s in range(27, 33):
        ic = start - step*s
        peaks = [None, None]
        for pattern in cut_types():
            charge = sum(v*t for v, t in zip(weights, terms(s, *pattern), strict=True))
            i = int(pattern[-1])
            peaks[i] = max(peaks[i], charge) if peaks[i] is not None else charge
            assert charge <= (ac if i else ic), (s, pattern)
        assert peaks == [ic, ac]
        table[s] = [s, *weights, ac, ic]
    return table


def static_bounds():
    short = prices()
    large = rows()
    core = literal("order67_lean/comparisonfloors/Core", "core13")
    core.extend(p[0] for p in literal("GeneralCap14CoreBandGraph", "extension"))
    floors = [(449, 9, 346), *literal("GeneralCap14Endpoint", "edgeLine")]
    for m, line in enumerate(floors, 79):
        check_line(m, line, 14, core)
    gaps = []
    big = []
    single = []
    for n in range(85, 90):
        edge = floors[n-1-79][0]
        assert 4*edge + 56 >= 2184 + 36*(n-85)
        for s in range(21, n+1):
            # For D >= E >= 8 some weight is at least 28 - D.
            # If not, (D-7)*s + E <= 2D.
            for debt in range(8, 6*s+1):
                assert (debt-7)*s + 8 > 2*debt
                single.append((n, s, debt))
        for s in range(27, 33):
            f = floors[n+26-s-79][0]
            t = 1 - Fraction(26*25, s*(s-1))
            assert 16*t <= 6
            limit = Fraction(4*row_totals(n, s, short[s]), 182)
            # E >= 16, D >= E, and W >= 4F + t*(20s + E - 2D).
            correction = 32*f + 96 + 8*t*(20*s-16)
            gap = 4921 - 100*(n-85) - (limit-correction)
            assert gap > 0
            gaps.append((gap, n, s))
        for s in range(33, n+1):
            row = large["scalar" + ("33" if s == 33 else "34" if s < 36 else "36")]
            assert row[1] == 0 and 28*row[2] == 18*row[3]
            bound = Fraction(18*row_totals(n, s, row), row[2])
            assert bound + 100*(n-85) <= 4920
            big.append((bound + 100*(n-85), n, s))
    print(f"{len(short)*len(list(cut_types()))} price checks, {len(gaps)} small cases.")
    print(f"{len(single)} one-deletion degree tests, 5 comparison prices.")
    print("Smallest strict reserve below 4921 (value,n,s)", min(gaps))
    print(f"{len(big)} large cases, highest adjusted bound (value,n,s)", max(big))


def histogram():
    # d, bare, bare into S, marked into S, active, multiplicity.
    profile = [
        (14, 6, 0, 8, True, 11), (14, 5, 0, 9, True, 16),
        (13, 13, 2, 0, False, 28), (13, 13, 3, 0, False, 14),
        (14, 14, 3, 0, False, 16),
    ]
    allowed = set(cut_types())
    assert all(tuple(r) in allowed for *r, _ in profile)
    assert sum(k for *_, k in profile) == 85
    assert sum(k for *_, live, k in profile if live) == 27
    totals = [sum(k*terms(27, *r)[i] for *r, k in profile) for i in range(9)]
    W, D, X, forward, reverse, E, hits, bare, mark = totals
    assert totals == [2064, 16, 190, 92, 40, 16, 220, 0, 0]
    assert forward >= 48 and min(reverse, hits) >= 0 and E >= 16
    assert bare == mark == 0 and 18*D + 28*X == 5608 > 4988
    # A saturated pure root has 11 inactive neighbours and three active
    # neighbours. Only the inactive ones can supply bare contacts to S.
    # See README.md for the proof that these contacts cannot suffice.
    assert 2*(27-3)-11 > 11*3
    print("Integral relaxation passes the three cut sums but violates the scalar.", totals)


def test_restriction(G):
    # Compute the ambient labels once. No criticality or cap is imputed.
    V = frozenset(range(len(G)))
    bare = [frozenset(y for y in G[x] if not G[x] & G[y]) for x in V]

    def degree(x, P):
        return len(G[x] & P) + len(bare[x] & P)

    def mass(P):
        return sum(degree(x, P) for x in P)

    count = 0
    for s in range(2, len(V) + 1):
        for group in combinations(V, s):
            P, S = V, frozenset(group)
            load = sum(degree(x, P) for x in S)
            initial = mass(P)
            for t in range(s, 1, -1):
                assert len(P & set(group)) == t
                assert len(P) + s == len(V) + t
                assert (s*(s-1) - t*(t-1))*load <= s*(s-1)*(initial - mass(P))
                v = max(S, key=lambda x: degree(x, P))
                assert mass(P) - mass(P-{v}) == 2*degree(v, P)
                S, P = S-{v}, P-{v}
                count += 1
    return count


if __name__ == "__main__":
    static_bounds()
    histogram()
    tests = [circulant(3), circulant(4), tripartite_pure(2, 2, 3, 2),
             graph(9, lambda x, y: x//3 != y//3)]
    print(sum(test_restriction(G) for G in tests), "actual weighted restrictions passed")
