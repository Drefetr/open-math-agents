"""Replay the direct cap-14 proof and the original 2,376 cap-13 cases.

Use Python 3.10+ with assertions enabled. All coefficients and comparison
floors are read from Lean. No solver or external data are needed. The Lean
proof checks the inequalities itself and is independent of this replay.
"""

from ast import literal_eval
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent


def literal(file, name):
    text = (ROOT / (file + ".lean")).read_text(encoding="utf-8")
    block = text.split("def " + name + " ", 1)[1].split(":=", 1)[1]
    content = block.split("[", 1)[1].split("]", 1)[0]
    return literal_eval("[" + content.replace("⟨", "(").replace("⟩", ")") + "]")


@cache
def repairs(d, b):
    private = [0]
    for j in range(1, 16):
        t = private[-1] + j + 1
        private.append(t - (t * j) % 2)
    # Evaluate the original optimisation over the maximum independent
    # pool and the isolated bare positions of a marked column.
    value = max(
        2 * (16 + (j > 1)) * p + 2 * j * b +
        (d - b) * min(12 + z, 2 * z + private[j-z])
        for p in range(15 - d)
        for j in (15 - d - p,)
        for z in range(j + 1)
    )
    exceptional = {10: 154 - 3*b, 11: 132 - 4*b, 12: 96 - 2*b}.get(d, 0)
    fast = 28 if d == 14 else max(448 - 30*d + max(d-b-6, 0), exceptional)
    assert value == fast, (d, b, value, fast)
    return value


def cut_types():
    for d in range(15):
        for b in range(d + 1):
            repairs(d, b)
            m = d - b
            if m == 1:
                continue
            for a in range(b + 1):
                for q in range(m + 1):
                    yield d, b, a, q, False
                    if q >= 8:
                        yield d, b, a, q, True


def terms(s, d, b, a, q, active):
    m, h, r = d - b, b - a, d - b - q
    bill = repairs(d, b)
    loss = max(0, 16*a - bill) if m == 0 else 0
    forward = 2*(a+q)*b + q*m - loss
    reverse = hits = 2*(h+r)*a + r*q
    reverse -= 2*h if a == 0 else 0
    if active:
        forward -= 2*b + m + 24 + 4*(84-d) - bill
    else:
        forward -= q
        y = s-a-q
        reverse -= q + max(4*y-bill, -2*b)
        first = max(y + 1 - comb(17-d, 3), 0) if d >= 11 else 0
        hits -= q + max(4*y-bill, 2*first)
    return (d+b, active*(6-b), (not active)*max(0, d-10),
            forward, reverse, active*(q-8), hits,
            h if active else -a, r if active else -q)


def rows():
    source = (ROOT / "GeneralCap14Prices.lean").read_text(encoding="utf-8")
    pattern = r"def (\w+) : CutPrice := ⟨([-0-9, ]+)⟩"
    table = {name: list(map(int, data.split(",")))
             for name, data in re.findall(pattern, source)}
    assert len(table) == 12
    patterns = list(cut_types())
    assert len(patterns) == 3060
    for name, row in table.items():
        s, *prices, ac, ic = row
        assert s >= 21 and min(prices[:7]) >= 0
        for x in patterns:
            bill = sum(w*t for w, t in zip(prices, terms(s, *x), strict=True))
            assert bill <= (ac if x[-1] else ic), (name, x)
    for x in patterns:
        d, b, a, q, active = x
        _, _, _, f, _, e, _, bf, mf = terms(21, *x)
        reserve = f + 28*bf + 16*a*active
        assert 6*(reserve + 25*mf) + 37*e + 162*active <= 59*b*active, x
        if d == b or d-b >= 5:
            assert reserve + 22*mf + 4*e + 40*active <= 12*b*active, x
    print(f"Verified 120 repair allowances and {len(patterns)} local degree patterns "
          f"for {len(table)} prices and both bare-incidence estimates.")
    return table


def upper(row, n, s, k=0):
    lo, w, debt, high, alpha, _, epsilon, _, _, _, ac, ic = row
    assert lo <= s <= n
    budget = s*ac + (n-s)*ic - alpha*(24+4*(n-85)*s) - epsilon*8*(k+1)
    if high:
        assert w == 0 and 28*debt == 18*high
        return Fraction(28*budget, high)
    if w:
        assert debt == 2*w
        return Fraction(budget, w)
    assert not debt
    return budget


def host_checks(table):
    scalar, width = [], []
    for n in range(85, 98):
        for s in range(21, n+1):
            assert upper(table["energyPrice"], n, s, 5) < 0
            if n >= 90:
                assert upper(table["orderPrice"], n, s) < 0
            if s >= 33:
                price = table["scalar33" if s == 33 else "scalar34" if s < 36 else "scalar36"]
                # 28X + 18D is even.
                bound = 2*(upper(price, n, s)//2)
                assert bound + 100*(n-85) <= 4980 < (n+1)*(n-27)
                scalar.append((bound, n, s))
            for k in range(min(5, s-20)):
                p = s if s < 26 else 26 if s <= 27 else 28
                estimate = upper(table[f"width{p}"], n, s, k)
                gap = 2184 + 36*(n-85) - 20*k - estimate
                assert gap > 0, (n, s, k, gap)
                width.append((gap, n, s, k))
    print(f"Scalar, {len(scalar)} checks. Largest bound (value, n, support) {max(scalar)}.")
    print(f"Width, {len(width)} checks. Least reserve (value, n, support, k) {min(width)}.")


def check_line(m, row, cap, child):
    f, a, u = row
    assert 2*a < m and f == -((-m*u) // (m-2*a))
    for d in range(cap + 1):
        assert a*d + u <= d*d + child[min(m-d-1, len(child)-1)], (m, d)


def final_debt(k, g):
    for j in reversed(range(k+1)):
        g += 6 - g//(21+j) - (g+1)//(21+j)
    return g


@cache
def min_paid(k, g):
    # Slow alternative to the monotone update in the proof. Enumerate
    # every possible selected bare deficit and recurse at the upper debt.
    if k < 0:
        return 0
    return min(40 - 4*r + min_paid(k-1, g+6-2*r)
               for r in range(min(6, g//(21+k))+1))


def endpoints():
    core = "order67_lean/comparisonfloors/Core"
    child12, child13 = literal(core, "core12"), literal(core, "core13")
    extension = literal("GeneralCap14CoreBandGraph", "extension")
    edges = literal("GeneralCap14Endpoint", "edgeLine")
    assert len(child12) == len(child13) == 68
    assert len(extension) == 9 and len(edges) == 10
    for m, row in enumerate(extension, 68):
        check_line(m, row, 13, child12)
        child13.append(row[0])
    for m, row in enumerate(edges, 80):
        check_line(m, row, 14, child13)
    assert min(x[0] for x in edges[5:]) >= 551 and 2*edges[-1][0] > 14*97
    fees, margins = [], []
    for k in range(5):
        fee = 28*(k+1) + 2*final_debt(k, 8*(k+1))
        assert fee <= min(min_paid(k, g)+2*g for g in range(8*(k+1), 6*89+1))
        fees.append(fee)
        for n in range(85, 90):
            gap = 4*edges[n-1-k-80][0] + fee + 20*k - 2184 - 36*(n-85)
            assert gap >= 0, (n, k, gap)
            margins.append((gap, n, k))
    print(f"Verified {len(extension)} extension lines, {len(edges)} comparison lines, "
          f"and {len(margins)} endpoints. Fees {fees}.")
    print("Tight lower prices (n, k)", [(n, k) for gap, n, k in margins if not gap])


def end_cost(k, g, cap, q):
    for j in reversed(range(1, k+1)):
        g += cap - 2*(g//(q+j))
    return g - g//q



def order67():
    strong13 = literal("GeneralAllowance", "strong13Table")
    margins = []
    for k in range(11):
        for g in range(216):
            allowance = 5 + 13 * k + g - end_cost(k, g, 13, 27)
            lhs = 7 * (1336 - 4 * strong13[66 - k] - 36 * (k + 1) + 2 * allowance)
            rhs = 3 * (27 + k) + 16 * (18 + 8 * k) + 7 * g - (107 if k < 10 else 57)
            margins.append((rhs - lhs, k, g))
    assert len(margins) == 2376 and min(margins)[0] == 5
    print(f"Order 67: {len(margins)} checks, minimum (reserve, k, g):", min(margins))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This replay needs assertions enabled.")
    host_checks(rows())
    endpoints()
    order67()
