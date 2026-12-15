"""Render and replay the colourable exclusion for exactly twenty-four highs."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11NineteenVerify import render_system
from Order67G11TwentyThreeVerify import check_rebates, pure
from Order67G11TriangleSeven import seven_rows
from Order67G11Verify import contacts, natural, profiles


def check_deficiency(obj, floors, limit):
    quotes = check_rebates(obj)
    assert obj['mu'] == obj['nu'] == 0
    prices = obj["P"][0]
    scale = obj["colour"]
    assert type(scale) is int and scale > 0
    g = [67*d - 2*d*d - 2*floors[66-d] for d in range(14)]
    counts = [0, 0]
    maxima = [None, None]
    for d, b, k, delta, m, _ in profiles(13, 67):
        h = d-b
        i = int(b >= 6)
        if h >= k+3:
            m = max(m, min((3*h+1)//2, 2*h-5+(h-k-3)**2))
        ell = contacts(13, 67, d, b)
        if d == b and b in (11, 12):
            ell = 146 if b == 11 else 164
        for t in range(b+1):
            if (b+k >= 11 and b-t > 6) or (b+k >= 12 and b-t > 5):
                continue
            if ell > 2*(4*(b-t)+12*t+11*h):
                continue
            j = natural(d-10) if b == 5 else int(6 <= b < 13 and d == b)
            a, c, u, v, marked, heavy, extra = quotes[0, j, b, t]
            assert u == heavy and extra == 0
            rebate = obj["beta"][b][t] if pure(0, j, b) else 0
            demand = t*u + (b-t)*v - a*ell + c*(4*(limit-i-t)-ell) + h*marked
            demand -= 4*rebate*(43-b+t)
            left = prices[natural(2*b+h-1-delta)][t]
            right = prices[natural(2*b+h-1-k)][t]
            cost = h*right
            if k > delta:
                assert h*delta <= 2*m <= h*k and left >= right
                cost += (h*k-2*m)*(left-right)//(k-delta)
            score = scale*max(g[x]+g[d+b-x] for x in range(b,d+1)) + demand + cost
            bonus = natural(h-3) if k+1 == h else 0
            score += obj["width"] * (d+b-bonus)
            q = 66 - d + k
            w = natural(k*(h-k) - k*delta)//2
            # The received count y enters affinely, hence its two endpoints suffice.
            score += max(
                obj["balance"]*(k-y) + obj["deletion"]*(
                    (67-2*d+2*y)*(100*d-50*h) - 200*floors[q] + 100*(w-k))
                for y in (0, h))
            counts[i] += 1
            maxima[i] = score if maxima[i] is None else max(maxima[i], score)
    return counts, maxima


def verify(obj):
    assert type(obj['width']) is int and obj['width'] > 0
    tri = seven_rows()
    assert type(obj["balance"]) is int and type(obj["deletion"]) is int and obj["deletion"] >= 0
    tri[12][57:59] = [240, 252]
    tri[13][67] = 326
    counts, maxima = check_deficiency(obj, tri[12], 24)
    gap = 43*maxima[0] + 24*maxima[1] - 4*tri[13][67]*obj['width']
    assert counts == [640, 330]
    assert maxima == [obj["low"], obj["high"]]
    assert gap == obj["population"] < 0
    print(f"n=67 H=24, counts {counts}, maxima {maxima}, gap {gap}")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate Lean literals")
    args = parser.parse_args()
    cert = Path(__file__).with_suffix(".json")
    data = cert.read_bytes()
    print(cert.name, sha256(data).hexdigest())
    obj = json.loads(data)

    common, marker, _ = render_system(obj).partition("theorem paidPairs")
    assert marker
    beta = ",\n  ".join(map(str, obj["beta"]))
    body = f"""import Order67G11TwentyFourLedgerCheck

/-! Regenerate with python Order67G11TwentyFourColour.py --write. -/
namespace Erdos151.Order67.G11.TwentyFour.Colour
open Band
set_option maxRecDepth 180000
set_option maxHeartbeats 0
{common}
def betaValues : List (List Nat) := [
  {beta}]

def rebate : Pure.Rebate := ⟨{obj['cap']}, fun b t =>
  ((betaValues[b]?).getD [])[t]?.getD 0⟩

theorem paidPairs : Pure.checkPairs L rebate = true := by decide +kernel
#print axioms paidPairs
theorem steps (f : Bool) : mixedSteps (L.prices f) = true := by cases f <;> decide +kernel
#print axioms steps

def deleteWeight : Int := {obj['deletion']}
def balanceWeight : Int := {obj['balance']}
def widthWeight : Int := {obj['width']}
def colour : Int := {obj['colour']}
def low : Int := {obj['low']}
def high : Int := {obj['high']}
end Erdos151.Order67.G11.TwentyFour.Colour
"""
    verify(obj)
    path = cert.with_name("Order67G11TwentyFourColourData.lean")
    if args.write:
        path.write_text(body, encoding="utf8", newline="\n")
    assert path.read_text(encoding="utf8") == body
    print("Matched", path.name)


if __name__ == "__main__":
    main()
