"""Exact replay of the direct cap-fifteen estimates.

Run with Python 3.10 or later and assertions enabled. All coefficients
and comparison data come from the Lean sources. The calculations use
only integers and rational numbers. Lean checks its own certificates.
"""

from fractions import Fraction
from functools import cache
from math import comb
import re

from ReplayCap14Direct import ROOT, check_line, literal


def shortcut():
    # Check the order-101 argument against the already committed floor.
    # Its graph upper bound holds even without a K4-freeness assumption.
    edges = literal("GeneralCap14Endpoint", "edgeLine")[85-80][0]
    assert edges == 551
    assert max(2*d*(101-2*d) for d in range(16)) == 2130 < 4*edges == 2204
    # Also check the numerical constants of the alternate triangle count.
    # The Lean proof prices oriented edges directly.
    floors = {80+i: row[0] for i, row in enumerate(literal("GeneralCap14Endpoint", "edgeLine"))}
    assert floors[89] > 7*89
    assert [14*m-2*floors[m] for m in range(85, 89)] == [88, 64, 40, 16]
    assert all(d*d+floors[100-d] >= 10*d+626 for d in range(12, 16))
    surviving = 101 - (3*15-3)
    marks = 101*88//surviving
    assert surviving == 59 and marks == 150
    assert 101*626 - (81*(101*15//2)+15*marks//2) == 784
    # Real graphs with triangles, and centres that remove their witnesses.
    # Pad all labelled graphs on five vertices to n >= 5*maxdegree.
    pairs = [(i, j) for i in range(5) for j in range(i)]
    became_bare = 0
    tight = 0
    for mask in range(1 << len(pairs)):
        nbr = [set() for _ in range(5)]
        host = []
        for bit, (x, y) in enumerate(pairs):
            if mask >> bit & 1:
                nbr[x].add(y)
                nbr[y].add(x)
                host.append((x, y))
        n = max(5, 5*max(map(len, nbr)))
        nbr.extend(set() for _ in range(n-5))
        total = 0
        for v in range(n):
            outside = set(range(n)) - {v} - nbr[v]
            for x, y in host:
                if x in outside and y in outside:
                    shared = nbr[x] & nbr[y]
                    bare = not (shared & outside)
                    became_bare += int(bool(shared) and bare)
                    total += 2*(1+bare)
        bound = 2*sum(len(row)*(n-2*len(row)) for row in nbr)
        assert total <= bound
        tight += int(total == bound)
    assert (became_bare, tight) == (780, 388)
    print(f"Non-neighbourhoods on 1024 padded graphs: {tight} equalities, "
          f"{became_bare} marked edges becoming bare. At 101, 2130 < 2204.")


def exterior():
    # Group size p leaves safe room h+1-p in its non-neighbourhood.
    # Check the Lean prices and also solve the small exact knapsack.
    source = (ROOT / "GeneralCap15Witness.lean").read_text(encoding="utf-8")
    prices = {}
    for inputs, a, u in re.findall(r"^  ((?:\| \d+,\d+ )+)=> \((\d+),(\d+)\)$",
                                    source, re.MULTILINE):
        for h, z in re.findall(r"\| (\d+),(\d+)", inputs):
            prices[int(h), int(z)] = int(a), int(u)
    assert len(prices) == 19
    maxima, exact, count = [], [], 0
    for d in range(8, 16):
        h = 15 - d
        room = (0, 2, 5, 8, 13, 17, 23, 29)[h]
        child = (literal("order67_lean/comparisonfloors/Small", f"core{h}")
                 if h else [0])
        candidates, integer = [], []
        for z in range(room+1):
            slack = h*z - 2*child[z]
            credit = [h+1 if h <= 1 else max(3, p) for p in range(h+2)]
            cost = []
            a, u = prices.get((h, z), (h*z+1, (h*z+1)*credit[-1]))
            for p in range(h+2):
                t = h+1-p
                lost = max(0, z - t*(t+3)//2 - p*(t+1))
                assert a*credit[p] <= u+lost
                cost.append(lost)
                count += 1
            bound = (d*u+slack)//a
            candidates.append(7*d - max(72-z, 144-2*z-bound))
            dp = [0]*(slack+1)
            for _ in range(d):
                dp = [max(c+dp[r-j] for j, c in zip(cost, credit) if j <= r)
                      for r in range(slack+1)]
            assert dp[-1] <= bound
            integer.append(7*d - max(72-z, 144-2*z-dp[-1]))
        maxima.append(max(candidates))
        exact.append(max(integer))
    assert maxima == [12, 12, 6, 2, -1, -4, -14, -24]
    print(f"Private groups ({count} line checks), loads at degrees 8-15", maxima)
    print("Integer relaxation of group charges", exact)


@cache
def repair(d, b):
    private = [0]
    for j in range(1, 17):
        t = private[-1] + j + 1
        private.append(t - t*j % 2)
    value = max(
        2*(17 + (d+u < 15))*u + 2*j*b + (d-b)*min(13+z, 2*z+private[j-z])
        for u in range(16-d)
        for j in (16-d-u,)
        for z in range(j+1)
    )
    special = {10: 202-5*b, 11: 179-5*b, 12: 156-5*b, 13: 104-2*b}
    fast = 30 if d == 15 else max(510-32*d+max(d-b-6, 0), special.get(d, 0))
    assert fast == value, (d, b)
    return value


def patterns():
    for d in range(16):
        for b in range(d+1):
            repair(d, b)
            m = d-b
            if m == 1:
                continue
            for a in range(b+1):
                for q in range(m+1):
                    yield d, b, m, a, q, False
                    if q >= 8:
                        yield d, b, m, a, q, True


def terms(s, d, b, m, a, q, live):
    delta, h, r = repair(d, b), b-a, m-q
    roots = 2*(a+q)*b + q*m
    if not m:
        roots -= max(0, 16*a-delta)
    first = 2*(h+r)*a + r*q
    reverse = first - 2*h*(a == 0)
    if live:
        roots -= 2*b + m + 24 + 4*(94-d) - delta
    else:
        roots -= q
        targets = s-a-q
        reverse -= q + max(4*targets-delta, -2*b)
        first -= q + max(4*targets-delta, 2*max(0, targets-comb(18-d, 3)+1))
    return (d+b, live*(2*(7-b)+a), roots, reverse, first, live*(q-8),
            h if live else -a, r if live else -q)


def prices():
    source = (ROOT / "GeneralCap15Prices.lean").read_text(encoding="utf-8")
    pattern = r"def (\w+) : WalkPrice := ⟨([-0-9, ]+)⟩"
    table = {key: tuple(map(int, raw.split(","))) for key, raw in re.findall(pattern, source)}
    types = list(patterns())
    assert len(table) == 15 and len(types) == 3966 and repair.cache_info().currsize == 136
    for name, (s, *weights, ac, ic) in table.items():
        assert min(weights[:6]) >= 0
        for x in types:
            lhs = sum(c*t for c, t in zip(weights, terms(s, *x), strict=True))
            assert lhs <= (ac if x[-1] else ic), (name, x)
    print(f"Verified 136 repair allowances and {len(table)} prices on {len(types)} patterns.")
    return table


def comparisons():
    core = "order67_lean/comparisonfloors/Core"
    child12, child13 = literal(core, "core12"), literal(core, "core13")
    for m, row in enumerate(literal("GeneralCap14CoreBandGraph", "extension"), 68):
        check_line(m, row, 13, child12)
        child13.append(row[0])
    early = literal("GeneralCap15Endpoint", "early")
    previous = literal("GeneralCap14Endpoint", "edgeLine")
    new = literal("GeneralCap15Endpoint", "terminal")
    assert (len(early), len(previous), len(new)) == (11, 10, 16)
    child14 = [None]*69
    for m, row in enumerate(early + previous, 69):
        check_line(m, row, 14, child13)
        child14.append(row[0])
    for m, row in enumerate(new, 85):
        check_line(m, row, 15, child14)
    print("Verified all 21 cap-14 and 16 cap-15 lines from the extended core-13 floor.")
    assert new[-1][0] == 1100 > 100*15//2
    source = (ROOT / "GeneralCap15Endpoint.lean").read_text(encoding="utf-8")
    raw = source.split("def mix (", 1)[1].split(": List Mix", 1)[0]
    mixed = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([0-9,]+)⟩", raw)]
    assert len(mixed) == 10
    for k, (a, u, t, v) in enumerate(mixed):
        assert 0 < 94-k-2*a and 0 <= a-t
        for g in range(6):
            m = 94-k+g
            for d in range(16):
                bound = max(a*d+u, t*d+v) + g*(5+(d+1)//2)
                assert bound <= d*d+child14[min(m-d-1, 89)], (m, d, k)
    print("Verified both mixed lines at 960 (depth, order, degree) triples.")
    return mixed


def bonuses():
    values = [28]
    for k in range(1, 10):
        values.append(((24+k)*values[-1] + 46*(14+8*k)) // (23+k))
    # Independent backwards minimisation over the shortfall ceiling.
    # Real walks are a subset of these states. Only 2E <= M is required.
    states = {}
    for k, value in enumerate(values):
        next_states = {}
        for reserve in range(2*(14+8*k), 21*100+1):
            costs = []
            for r in range(min(14, (reserve-14-8*k)//(24+k))+1):
                costs.append(44-2*r + (states[reserve-r] if k else 0))
            least = min(costs)
            assert (24+k)*(least-44*(k+1)) + 2*(k+1)*reserve >= value
            next_states[reserve] = least
        states = next_states
    print("Weighted payment bonuses", values)
    return values


def verify(table, mixed, payment):
    widths = [row for name, row in table.items() if name.startswith("width")]
    margins = []
    for n in range(95, 101):
        for s in range(24, n+1):
            if s >= 34:
                lo, w, r, roots, _, _, e, _, _, ac, ic = table[
                    "energy44" if s >= 44 else "energy34"]
                assert s >= lo and w == r == 0
                assert ac*s + ic*(n-s) < roots*(3*94+4*(n-95)*s) + e*94
            lo, w, r, roots, _, _, e, _, _, ac, ic = max(row for row in widths if row[0] <= s)
            for k, (a, u, t, v) in enumerate(mixed):
                if 24+k > s:
                    break
                j, m, E = k+1, 94-k, 14+8*k
                c, lam = a-t, m-2*a
                assert w > 0 and lam*ic <= 4*(u+5*m)*w
                assert s < 39 or lam*(ac-ic) <= w*(4*(v-u)-44*c)
                # W + coefficient*M. Both the comparison and the price
                # weaken with the reserve, which satisfies M >= 2E.
                coefficient = Fraction(2*j*(lam+c), (24+k)*lam)
                extra = r - w*coefficient
                assert extra >= 0
                lower = (4*(m*u+(v-u)*(s-j))+2*c*(E-22*s+8*j)
                         + 4*(u+5*m)*(n-95) + (lam+c)*(44*j+Fraction(payment[k], 24+k)))/lam
                upper = (ac*s + ic*(n-s) - roots*(3*E+4*(n-95)*s) - (e+2*extra)*E)/w
                assert lower > upper, (n, s, k, lower, upper)
                margins.append((lower-upper, n, s, k))
    print(f"Checked {len(margins)} triples. Minimum (margin, n, s, k)", min(margins))
    print("Minimum width margins by depth",
          [str(min(r[0] for r in margins if r[3] == k)) for k in range(10)])


def ninety_nine():
    """Replay the equality case at 49 and its effect at order 99."""
    core = "order67_lean/comparisonfloors/Core"
    f9, f10, f11, f12, f13 = (literal(core, f"core{i}") for i in range(9, 14))
    slack40 = [d*d+f9[39-d]-(4*d+96) for d in range(11)]
    slack49 = [d*d+f10[48-d]-(5*d+144) for d in range(12)]
    assert 40*96 == (40-2*4)*120
    assert all(x >= (d != 6) for d, x in enumerate(slack40))
    assert (49-2*5)*181 - 49*144 == 3
    assert all(x >= (0 if d in (7, 8) else 2 if d == 6 else 4)
               for d, x in enumerate(slack49))
    # A lone vertex of degree six has only neighbours of degree >= 7.
    assert 6*7+f10[42] > 181
    seven = 49*8-2*181
    eight = 49-seven
    assert (seven, eight) == (30, 19)
    # Check every possible count of sevens in the neighbourhood.
    minima = {}
    for d in (7, 8):
        children = [(a, 181-(8*d-a)) for a in range(d+1)
                    if 181-(8*d-a) >= f10[48-d]]
        minima[d] = min(children)[0]
    assert minima == {7: 5, 8: 3}
    a = minima[8]
    assert 181-(8*8-a) == 120
    # A 6-regular child would give exactly one path to every
    # remaining seven. This is fewer than the sum over the middle rows.
    assert a*minima[7] + (8-a)*minima[8] == 30 > (seven-a)*(7-6) == 27
    assert 5*seven + 4*eight == 226 > 7*seven == 210
    f11[49] = 182
    f13.extend(x[0] for x in literal("GeneralCap14CoreBandGraph", "extension"))
    f14 = [None]*80 + [x[0] for x in literal("GeneralCap14Endpoint", "edgeLine")]
    for c, m, row, child, target in [
            (12, 59, (263, 7, 200), f11, f12),
            (13, 70, (367, 7, 293), f12, f13),
            (14, 84, (533, 11, 393), f13, f14)]:
        check_line(m, row, c, child)
        assert target[m]+1 == row[0]
        target[m] = row[0]
    # Sum of deficits is 1485-2e. Each deficient vertex needs at
    # least 743-e among its neighbours. The two sets are disjoint.
    need = min(15*d+f14[min(98-d, 89)] for d in range(15))
    assert 99*15 % 2 == 1 and need == 743
    assert all(2*(need-e) > 99*15-2*e for e in range(99*15//2+1))
    print("Comparison floors 182, 263, 367, 533. At 99, every defect needs at least 743-e.")


def boundary_example():
    # A diagnostic for the lower endpoint. This is a list of row counts,
    # not a graph. At n=94 the summed inequalities can be simultaneously
    # feasible even if we grant a last witness on 24 vertices of excess 14.
    # Each row gives count, degree, bare, marked, active bare, active marked, live.
    hist = [(7, 15, 5, 10, 0, 10, True), (17, 15, 7, 8, 0, 8, True),
            (14, 14, 14, 0, 2, 0, False), (42, 15, 15, 0, 2, 0, False),
            (14, 15, 15, 0, 3, 0, False)]
    assert sum(count for count, *_ in hist) == 94
    legal = set(patterns())
    assert all(tuple(x) in legal for _, *x in hist)
    s = sum(count for count, *_, live in hist if live)
    # terms() prices active roots at 95. The demand drops by four per
    # active vertex at 94.
    width, reserve, roots, rev, hit, energy, bare, mark = [
        sum(count*terms(s, *x)[i] for count, *x in hist) for i in range(8)]
    assert (s, width, reserve, energy) == (24, 2586, 28, 14)
    assert roots + 4*s == 762 >= 3*energy
    assert (rev, hit, bare, mark) == (0, 140, 0, 0)
    # Delete one of the 17 active rows with seven bare neighbours.
    # All seven losses may hit inactive rows of degree 15. Eight
    # remaining active rows lose a marked incidence.
    p = 4*7 + 2*8
    assert 24*(p-44)+2*reserve >= 28
    child = [None]*69 + [row[0] for row in (
        literal("GeneralCap15Endpoint", "early") + literal("GeneralCap14Endpoint", "edgeLine"))]
    inactive = [14]*21+[15]*49
    active = [[10]*12+[11]*11, [10]*10+[11]*13]
    assert 2*sum(map(sum, active)) + p + 16 == 2*(22*s-energy)
    # The exact child costs dominate every supporting line, even
    # with different lines on the two classes.
    for a, edges in zip(active, (635, 636), strict=True):
        degrees = a + inactive
        assert len(degrees) == 93 and sum(degrees) == 2*edges
        assert sum(d*d + child[92-d] for d in degrees) <= 93*edges
    assert width == 2*(635+636)+p
    # A focused neighbour count rules out this histogram in a real
    # capped host. See Cap14Research/Cap15.md for the argument.
    need = (2*22 - 13) - 2*13
    assert 42*need == 210 > 14*12 == 168
    print("Order 94 diagnostic: relaxed rows pass, required incidences 210 > 168.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This replay needs assertions enabled.")
    shortcut()
    exterior()
    verify(prices(), comparisons(), bonuses())
    ninety_nine()
    boundary_example()
