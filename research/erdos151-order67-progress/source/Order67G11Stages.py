"""Replay the two G12 stages on the arithmetic certified by the labelled tables.

Run python -B Order67G11Stages.py. This checks the numerical deductions.
The Lean graph arguments supply the labelled rows and their hereditary use.
"""
import json
from pathlib import Path

from Order67G11Render import render
from Order67G11Verify import natural, profiles

ROOT = Path(__file__).resolve().parent
LOWER = [16726, 17018, 19339, 20757, 21751, 23882]
UPPER = [20461, 22748, 24081, 25519, 26704]
WIDE = [21550, 22750, 24060, 25160, 26200, 28350]


def check_conversion():
    cert = json.loads((ROOT / "Order67G11Certificate.json").read_bytes())
    assert render(cert, 14) == (ROOT / "Order67G11Data.lean").read_text("utf-8-sig")
    price39 = {r["n"]: r["floor"] for r in cert["rows"] if r["s"] == 11 and r["j"] == 39}
    price31 = {r["n"]: r["floor"] for r in cert["rows31"] if r["s"] == 12 and r["j"] == 31}
    for q, target in enumerate(LOWER, 48):
        # P39 = 100B + 61M, P31 = P39 + 8M.
        budget = (5*q+65)//2
        marked = max(0, (price39[q] - 100*budget + 60)//61)
        bound = price39[q] + 8*marked
        assert target <= bound
        print(f"s=11 q={q} P39>={price39[q]} B<={budget} M>={marked} P31>={bound} target={target}")
    for q, target in enumerate(WIDE, 55):
        assert price31[q] >= target and (q == 60 or price31[q] >= UPPER[q-55])
        print(f"s=12 q={q} P31>={price31[q]} wide={target}", *([f"raw={UPPER[q-55]}"] if q<60 else []))

    # Stronger historical comparison, separate from the five raw rows.
    older = json.loads((ROOT / "Order67G11TwentyTables.json").read_bytes())
    p33 = next(r["floor"] for r in older["12_12"] if r["n"] == 55 and r["j"] == 33)
    p37 = next(r["floor"] for r in cert["rows"] if r["n"] == 55 and r["j"] == 37)
    budget = (5*55+5*12)//2
    marked = (p33-100*budget+66)//67
    assert (p33, p37, budget, marked) == (21920, 20955, 167, 78)
    assert p33+3*marked >= 22154 and (p33+p37+1)//2 >= 21438 and p33+2*marked >= 22076
    print(f"q=55 H<=12 P33>={p33} P37>={p37} B<={budget} M>={marked}")
    print("P30>=22154 P35>=21438 P31>=22076")


def scan(n, s, a, c, qmin, qmax, prices, lo, hi, count, expected):
    assert 0 <= 138*a <= 200*c
    private = [0]
    for i in range(1, s+2):
        z = private[-1]+i+1
        private.append(z-z*i%2)
    rows, reached, maxima = 0, set(), [None, None]
    for d, b, k, delta, m, _ in profiles(s, n):
        h, q = d-b, n-1-d+k
        if b > 10 or q > qmax:
            continue
        assert q >= qmin and (q != qmin or b >= 6)
        price = prices[min(q-qmin, len(prices)-1)]
        w = natural(m-k*delta)
        pool = max(2*(s+4)*(s+1-d-j)+2*b*j+h*private[j] for j in range(1, s+2-d))
        floor = natural(4*(n-1-d)-pool)
        r = ((n-2*d)*(100*d-31*h)-2*price+(138*s+172)*k+138*w
             + 2*h*natural(100*d-31*h+31*(s-5)-100*s))
        z = a*r+100*c*(2*((d-1)*b+h*(h-1)//2-m)-floor)
        high = int(b >= 6)
        assert z <= (hi if high else lo), (n, d, b, k, z)
        maxima[high] = z if maxima[high] is None else max(z, maxima[high])
        rows += 1
        reached.add(q)
    bound = max((n-i)*lo+i*hi for i in range(14))
    assert reached == set(range(qmin, qmax+1)) and maxima == [lo, hi]
    assert rows == count and bound == expected < 0
    print(f"n={n} q={qmin}..{qmax} rows={rows} maxima={maxima} population<={bound}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check_conversion()
    scan(60, 12, 3, 10, 48, 52, LOWER[:-1], -23760, 85892, 61, -124)
    scan(67, 13, 2, 7, 55, 59, UPPER, -15904, 66054, 94, -114)
    scan(60, 12, 3, 10, 48, 59, LOWER, -23760, 85892, 207, -124)
    scan(67, 13, 11, 36, 55, 66, WIDE, -78884, 325339, 261, -30329)
