"""Render and replay the nineteen-high colourable exclusion at order 67."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11SeventeenVerify import check_ledgers
from Order67G11Verify import contacts, natural, profiles, triangle_rows


def render(obj, name='Nineteen'):
    quotes = []
    for b, groups in enumerate(obj["quotes"]):
        assert len(groups) == (4 if b == 5 else 1)
        rows = []
        for group in groups:
            assert len(group) == b+1
            rows.append("[" + ", ".join("⟨" + ",".join(map(str, q)) + "⟩" for q in group) + "]")
        quotes.append("  [" + ",\n   ".join(rows) + "]")
    body = """import Order67G11MixedTests

/-! Regenerate with python Order67G11NineteenColour.py --write. -/
namespace Erdos151.Order67.G11.Nineteen.Colour
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def quoteRows : List (List (List Quote)) := [
"""
    body += ",\n".join(quotes) + "]\n\n"
    body += "def ledger : List (List Nat) := [\n  " + ",\n  ".join(map(str, obj["P"])) + "]\n"
    body += """
def R : Quotes := fun i b t => (((quoteRows[b]?).getD [])[i]?.getD [])[t]?.getD default

def P : MarkLedger := fun z t => ((ledger[z]?).getD [])[t]?.getD 0

theorem paidPairs : mixedPairs R = true := by decide +kernel
theorem paidMarks : mixedMarks R P = true := by decide +kernel
theorem convexSteps : mixedSteps P = true := by decide +kernel

#print axioms paidPairs
#print axioms paidMarks
#print axioms convexSteps
"""
    for key in ("colour", "low", "high"):
        body += f"\ndef {key} : Int := {obj[key]}\n"
    if "star" in obj:
        body += f"\ndef starWeight : Int := {obj['star']}\n"
    return (body + "\nend Erdos151.Order67.G11.Nineteen.Colour\n").replace("Nineteen", name)


def check_deficiency(obj, floors, limit):
    quotes = check_ledgers(obj)
    prices = obj["P"]
    scale = obj["colour"]
    assert type(scale) is int and scale > 0
    g = [67*d - 2*d*d - 2*floors[66-d] for d in range(14)]
    star_weight = obj["star"] if limit == 21 else 0
    assert type(star_weight) is int and star_weight >= 0
    counts = [0, 0]
    maxima = [None, None]
    for d, b, k, delta, m, _ in profiles(13, 67):
        h = d-b
        i = int(b >= 6)
        if h >= k+3:
            m = max(m, min((3*h+1)//2, 2*h-5+(h-k-3)**2))
        ell = contacts(13, 67, d, b)
        for t in range(b+1):
            if t+i >= limit-17 and 66-d+k > 59:
                continue
            if ell > 2*(4*(b-t)+12*t+11*h):
                continue
            a, c, u, v, marked = quotes[d, b, t]
            demand = t*u + (b-t)*v - a*ell + c*(4*(limit-i-t)-ell) + h*marked
            left = prices[natural(2*b+h-1-delta)][t]
            right = prices[natural(2*b+h-1-k)][t]
            cost = h*right
            if k > delta:
                assert h*delta <= 2*m <= h*k and left >= right
                cost += (h*k-2*m)*(left-right)//(k-delta)
            score = scale*max(g[x]+g[d+b-x] for x in range(b,d+1)) + demand + cost
            if star_weight:
                deficit = natural(ell//2 - 4*(b-t) - 12*t - 3*h - 21) if k+1 == h else 0
                score += star_weight * (h*natural(b-5) - deficit)
            counts[i] += 1
            maxima[i] = score if maxima[i] is None else max(maxima[i], score)
    assert maxima == [obj["low"], obj["high"]]
    return counts, maxima


def verify(obj):
    counts, maxima = check_deficiency(obj, triangle_rows()[12], 19)
    upper = max((67-i)*maxima[0]+i*maxima[1] for i in range(20))
    gap = upper
    assert sum(counts) == 833
    assert gap == obj["population"] == -37832
    print(f"n=67 H<=19, counts {counts}, maxima {maxima}, gap {gap}")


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
    body = render(obj)
    verify(obj)
    path = cert.with_name("Order67G11NineteenColourData.lean")
    if args.write:
        path.write_text(body, encoding="utf8", newline="\n")
    assert path.read_text(encoding="utf8") == body
    print("Matched", path.name)


if __name__ == "__main__":
    main()
