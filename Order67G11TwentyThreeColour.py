"""Render and replay the colourable exclusion for exactly twenty-three highs."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11NineteenColour import render
from Order67G11SeventeenVerify import check_ledgers
from Order67G11TriangleSeven import seven_rows
from Order67G11Verify import contacts, natural, profiles


def check_deficiency(obj, floors, limit):
    quotes = check_ledgers(obj)
    prices = obj["P"]
    scale = obj["colour"]
    assert type(scale) is int and scale > 0
    g = [67*d - 2*d*d - 2*floors[66-d] for d in range(14)]
    star_weight = obj["star"]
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
    assert maxima == [obj["low"], obj["high"]]
    return counts, maxima


def verify(obj):
    assert type(obj['width']) is int and obj['width'] > 0
    tri = seven_rows()
    assert type(obj["balance"]) is int and type(obj["deletion"]) is int and obj["deletion"] >= 0
    tri[12][57:59] = [240, 252]
    tri[13][67] = 326
    counts, maxima = check_deficiency(obj, tri[12], 23)
    gap = 44*maxima[0] + 23*maxima[1] - 4*tri[13][67]*obj['width']
    assert sum(counts) == 993
    assert gap == obj["population"] == -1389885
    print(f"n=67 H=23, counts {counts}, maxima {maxima}, gap {gap}")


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
    body = render(obj, 'TwentyThree').replace('def starWeight',
        f"def deleteWeight : Int := {obj['deletion']}\n\ndef balanceWeight : Int := {obj['balance']}\n\ndef widthWeight : Int := {obj['width']}\n\ndef starWeight")
    verify(obj)
    path = cert.with_name("Order67G11TwentyThreeColourData.lean")
    if args.write:
        path.write_text(body, encoding="utf8", newline="\n")
    assert path.read_text(encoding="utf8") == body
    print("Matched", path.name)


if __name__ == "__main__":
    main()
