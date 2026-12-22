"""Replay the order-60 scan and the sixteen-high predecessor columns.

Run python Order67G11SixteenCeiling.py. This checks the arithmetic.
Order67G11SixteenCeiling.lean proves the graph statement.
"""

import json
from pathlib import Path

from Order67G11Verify import contacts, natural, price, profiles, triangle_rows, verify_rows


def offer(b, t):
    raw = 920 if 22*b > 98+8*(b-t)+18*t else 0
    extra = 1098 if 22*b > 98+4*(15-t)+6*(b-t)+12*t else 0
    high = b >= 6
    supply = 2*(180*(b-t)+1098*natural(b-t-(6 if high else 3))+920*natural(b-10))
    if high:
        return raw, 180+extra, supply+12*extra+18*raw, 6*extra+8*raw-3272
    return 0, 0, supply+3272, 0


def surplus(b, t, c, u):
    raw, clipped, hi, lo = offer(b, t)
    pay = hi if c >= 6 else lo
    return pay - 2*(raw*natural(c-1) + clipped*(c-u))


def scan(done):
    types = [(b, t) for b in range(13) for t in range(b+1)]
    for b, t in types:
        for c, u in types:
            assert surplus(b, t, c, u) + surplus(c, u, b, t) >= 0
    print(f"{len(types)**2} bare pair comparisons")

    maxima = [None, None]
    count = [0, 0]
    for d, b, k, delta, m, charge in profiles(12, 60):
        h = d-b
        floor = price(done, 11, 59-d+k)
        if floor is None:
            continue
        if h >= k+3:
            charge -= 2*natural(min((3*h+1)//2, 2*h-5+(h-3-k)**2)-m)
        tail = natural(k*(h-k-delta))//2
        ell = contacts(12, 60, d, b)
        i = int(b >= 6)
        for t in range(b+1):
            if ell > 2*(4*(b-t)+11*t+10*h):
                continue
            raw, clipped, hi, lo = offer(b, t)
            for r in range(i*h+1):
                marked = 15*h + 5*r
                all_cost = charge - 2*t*(t-1+2*i) + 4*i*(15-r)
                demand = (t*hi + (b-t)*lo + raw*(marked-ell)
                          + clipped*(marked+4*natural(15-t-r)-ell))
                for y in range(h+1):
                    deletion = (60-2*d+2*y)*(100*d-39*h)-2*floor+122*(tail-k)
                    score = deletion + 1854*(k-y) + 409*all_cost + demand
                    maxima[i] = score if maxima[i] is None else max(maxima[i], score)
                    count[i] += 1
    total = max((60-H)*maxima[0]+H*maxima[1] for H in range(17))
    assert count == [2562, 4409] and maxima == [-5192, 12498] and total == -28480
    print(f"n=60, H<=16, local counts {count}, maxima {maxima}, population bound {total}")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    obj = json.loads(Path(__file__).with_name("Order67G11SixteenCertificate.json").read_bytes())
    assert obj["weights"] == [50, 46, 43, 39, 32]
    assert obj["orders"] == {"8": 34, "9": 40, "10": 47, "11": 54, "12": 59}
    done = {}
    verify_rows(obj["rows"], triangle_rows(), dict(enumerate(obj["weights"], 8)),
                done, 16, obj["orders"])
    scan(done)


if __name__ == "__main__":
    main()
