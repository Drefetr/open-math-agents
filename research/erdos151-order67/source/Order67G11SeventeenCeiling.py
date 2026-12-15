"""Verify the order-60 mixed ledger using the cap-eleven child tables."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11SeventeenVerify import check_ledgers, render
from Order67G11Verify import contacts, profiles, natural


def compare(obj):
    assert obj["j"] == 40 and obj["deletion"] == 4 and obj["balance"] == 7360
    assert obj["core"] == obj["coreY"] == obj["core9"] == 0
    tab = json.loads(Path(__file__).with_name("Order67G11SeventeenTables.json").read_bytes())
    for j in ("16", "17"):
        prices = [row["floor"] for row in tab[j]["rows"] if row["s"] == 11 and 47 <= row["n"] <= 54]
        assert prices == obj["prices"][j] and len(prices) == 8
    quotes, p = check_ledgers(obj), obj["P"]
    best, count = [None, None], 0
    for d, b, k, delta, m, _ in profiles(12, 60):
        h, q, i = d-b, 59-d+k, int(b >= 6)
        if q >= 55:
            continue
        assert q >= 47
        ell = contacts(12, 60, d, b)
        if k+3 <= h:
            m = max(m, min((3*h+1)//2, 2*h-5+(h-3-k)**2))
        w = natural(k*(h-k)-k*delta)//2
        for t in range(b+1):
            if ell > 2*(4*(b-t)+11*t+10*h):
                continue
            a, c, u, v, marked = quotes[d, b, t]
            quote = t*u+(b-t)*v-a*ell+c*(4*(17-i-t)-ell)+h*marked
            f = obj["prices"]["16" if i+t else "17"][q-47]
            first = p[natural(2*b+h-1-delta)][t]
            last = p[natural(2*b+h-1-k)][t]
            cost = h*last
            if k > delta:
                cost = (natural(h*k-2*m)*first+natural(2*m-h*delta)*last)//(k-delta)
            for y in range(h+1):
                deletion = (60-2*d+2*y)*(100*d-40*h)-2*f+120*(w-k)
                value = obj["deletion"]*deletion + obj["balance"]*(k-y) + quote + cost
                if best[i] is None or value > best[i]:
                    best[i] = value
                count += 1
    total = max((60-i)*best[0]+i*best[1] for i in range(18))
    assert best == [obj["low"], obj["high"]] and total == obj["population"] == -10860
    print(f"Checked {count} scores, exact maxima {best}, population bound {total}")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="Regenerate the Lean data")
    args = ap.parse_args()
    src = Path(__file__).with_suffix(".json")
    obj = json.loads(src.read_bytes())
    print(src.name, sha256(src.read_bytes()).hexdigest())
    compare(obj)
    file = src.with_name("Order67G11SeventeenCeilingData.lean")
    data = render(obj).replace("G11.Seventeen", "G11.Seventeen.Ceiling").replace(
        "Order67G11SeventeenVerify.py", "Order67G11SeventeenCeiling.py")
    if args.write:
        file.write_text(data, encoding="utf8", newline="\n")
    assert file.read_text("utf-8") == data
    print("Matched", file.name)


if __name__ == "__main__":
    main()
