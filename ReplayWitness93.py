"""Independent degree census and research checks for order 93, cap 15.

Run python -B ReplayWitness93.py. Only the supported order-22 exclusion
is in General93Witness.lean. No Lean proof imports this script.
"""

import re
from itertools import combinations

from ReplayCap94 import ROOT, parse


def order22():
    before_cut = []
    for lights in range(23):
        for nines in range(23 - lights):
            tens = 22 - lights - nines
            excess = nines + 2 * tens
            if excess % 2 or 11 * excess + 3 * tens > 13 * 22:
                continue
            if 4 * lights <= 3 * tens and 3 * (lights + nines) <= 10 * tens:
                before_cut.append((lights, nines, tens, excess))
    assert before_cut == [(4, 12, 6, 24), (5, 10, 7, 24)]
    for l, n, t, e in before_cut:
        assert 10 * t > 8 * l + 2 * n
        print(f"q=22  {(l, n, t, e)}  cut requires {10*t} <= {8*l+2*n}")


def light_masks():
    """Test the necessary responses to every selection in an eight-link.

    Use only the old chart rows. Missing positions are Z, survivors are
    its complement. With maximum degree eleven each survivor can lose
    at most two neighbours, and only sources can lose any. Every missing
    source contributes at least two to load(Z). Use the *ordered* mass.
    """
    path = ROOT / "order67_lean/lowerdensity/SmallData.lean"
    cases = re.findall(r"def link\d+ : Case := ⟨(\[.*?\]),", path.read_text(encoding="utf-8"))
    links = [r for r in map(parse, cases) if len(r) == 8]
    assert len(links) == 7
    # Minimum number of witness edges permitting all eight selections.
    thresholds = []
    chart_minima = []
    for r in links:
        first = len(thresholds)
        for i, row in enumerate(r):
            assert 0 <= row < 256 and not (row >> i & 1)
            assert all((row >> j & 1) == (r[j] >> i & 1) for j in range(8))
        for count in range(4):
            for indices in combinations(range(8), count):
                sources = sum(1 << i for i in indices)
                best = [None] * 8
                for z in range(1, 256):
                    mass = 0
                    for i, row in enumerate(r):
                        lost = (row & z).bit_count()
                        if z >> i & 1:
                            mass += lost
                        elif lost > (2 if sources >> i & 1 else 0):
                            break
                    else:
                        bill = 136 + 14*z.bit_count() + 4*(z & sources).bit_count() - mass
                        for i in range(8):
                            if z >> i & 1 and (best[i] is None or bill < best[i]):
                                best[i] = bill
                thresholds.append(None if None in best else (max(best) + 1) // 2)
        chart_minima.append(min(t for t in thresholds[first:] if t is not None))
    assert chart_minima == [109, 105, 106, 112, 105, 106, 106]
    print("Minimum edge requirement by chart:", chart_minima)
    assert len(thresholds) == 651
    counts = [sum(t is not None and t <= m for t in thresholds) for m in (103, 104, 105)]
    assert counts == [0, 0, 6]
    print(f"Seven charts, {len(thresholds)} masks of at most three sources. "
          f"Feasible at 103, 104, 105 edges: {counts}")

def projected(q):
    """Degree-only projection, not a graph existence test. See the research note."""
    by_excess = {}
    for b in range(q + 1):  # elevens
        for t in range(q - b + 1):
            for n in range(q - b - t + 1):
                l = q - n - t - b
                e = n + 2*t + 3*b
                if e % 2 or 3*e <= 2*q or 11*e + 3*t + 9*b > (2*q-31)*q:
                    continue
                edges = 4*q + e // 2
                assert edges <= 114
                if edges <= 107 and (23 if n >= 5 else 24)*l > 28*t + 54*b:
                    continue
                if edges <= 104 and 4*l > 4*t + 6*b:
                    continue
                if q == 23:
                    # An eleven has five or six lights, at most one ten,
                    # no other eleven and at least four nines.
                    if b and (l < 5 or n < 4):
                        continue
                    # At most 6b nines see any eleven. Apply the proof
                    # of nine_tens locally to each of the other nines.
                    if edges <= 105:
                        demand = 3*max(0, n - 6*b) + (4 if edges <= 104 else 3)*l
                        if demand > 10*t + 6*b:
                            continue
                if q == 24:
                    if b and l < 3:
                        continue
                    if edges <= 109 and 4*l > 6*t + 12*b:
                        continue
                    # Each nine needs two units of boundary capacity.
                    if edges <= 109 and 4*l + 2*n > 10*t + 22*b:
                        continue
                by_excess.setdefault(e, []).append((l, n, t, b))
    return by_excess


def transfers():
    """Local arithmetic only. The graph arguments are in the research note."""
    for d, clients in enumerate((0, 5, 6, 9, 11, 14, 15), start=9):
        cost = 40 + clients * (12 if d == 10 else 17)
        assert cost <= 50*(d-8) and (d == 10 or cost < 50*(d-8))
    for d, lights in enumerate((9, 10, 11, 10, 11, 14, 15), start=9):
        for l in range(lights + 1):
            for clients in range(min(l, {9: 0, 10: 6, 11: 7}.get(d, l)) + 1):
                if d == 11 and clients == 7 and l > 7:
                    continue
                bonus = 13 if d == 10 else 26 if d <= 12 else 29
                assert 61 + 3*l + bonus*clients <= 88*(d-8)
    for t in range(9):
        for u in range(9-t):
            if t + 2*u < 4:
                continue
            if (t, u) != (0, 2):
                assert 12*t + 17*u >= 40
            assert 16*t + 29*u + (3 if (t, u) == (0, 2) else 0) >= 61
    assert 61*26 > 88*18


if __name__ == "__main__":
    order22()
    light_masks()
    transfers()
    for q in (23, 24):
        rows = projected(q)
        assert min(rows) == 24
        counts = {e: len(profiles) for e, profiles in rows.items()}
        expected = ({24: 18, 26: 34, 28: 11} if q == 23 else
                    {24: 52, 26: 61, 28: 67, 30: 65, 32: 34, 34: 2})
        assert counts == expected
        for e in sorted(rows):
            print(f"Relaxed q={q} E={e} ({len(rows[e])} profiles in degree order 8..11):", rows[e])
