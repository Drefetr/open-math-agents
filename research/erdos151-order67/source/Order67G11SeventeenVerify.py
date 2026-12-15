"""Render and independently replay the two order-67 tests through seventeen highs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11Verify import contacts, profiles, natural, triangle_rows, LINK

ROOT = Path(__file__).resolve().parent


def render(o):
    quotes = []
    for b, groups in enumerate(o["quotes"]):
        lines = []
        assert len(groups) == (4 if b == 5 else 1)
        for row in groups:
            assert len(row) == b+1
            lines.append("[" + ", ".join("⟨" + ",".join(map(str, q)) + "⟩" for q in row) + "]")
        quotes.append("  [" + ",\n   ".join(lines) + "]")
    body = """import Order67G11MixedTests

/-! The mixed contact certificate. Regenerate with
python Order67G11SeventeenVerify.py --write. -/
namespace Erdos151.Order67.G11.Seventeen
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def quoteRows : List (List (List Quote)) := [
"""
    body += ",\n".join(quotes) + "]\n\n"
    body += "def ledger : List (List Nat) := [\n  " + ",\n  ".join(map(str, o["P"])) + "]\n"
    body += """
def R : Quotes := fun i b t => (((quoteRows[b]?).getD [])[i]?.getD [])[t]?.getD default

def Q : Quotes := chosenQuotes R

def P : MarkLedger := fun z t => ((ledger[z]?).getD [])[t]?.getD 0

theorem paidPairs : mixedPairs R = true := by decide +kernel
theorem paidMarks : mixedMarks R P = true := by decide +kernel
theorem convexSteps : mixedSteps P = true := by decide +kernel

#print axioms paidPairs
#print axioms paidMarks
#print axioms convexSteps
"""
    for k in ("deletion", "balance", "core", "core9", "coreY", "low", "high"):
        ty = "Int" if k in ("balance", "low", "high") else "Nat"
        body += f"\ndef {k} : {ty} := {o[k]}\n"
    return body + "\nend Erdos151.Order67.G11.Seventeen\n"


def check_ledgers(o):
    p = o["P"]
    assert len(o["quotes"]) == 14 and len(p) == 27
    assert all(len(row) == 14 and all(type(x) is int and x >= 0 for x in row) for row in p)
    for t in range(14):
        for z in range(26):
            assert p[z][t] <= p[z+1][t]
            if z < 25:
                assert 2*p[z+1][t] <= p[z][t] + p[z+2][t]
    quotes = {}
    for d in range(14):
        for b in range(d+1):
            slot = max(0, d-10) if b == 5 else 0
            for t, row in enumerate(o["quotes"][b][slot]):
                assert len(row) == 5 and all(type(x) is int for x in row)
                assert min(row[:2]) >= 0
                quotes[d, b, t] = row
    for (_, b, t), (a, c, u, v, m) in quotes.items():
        for (_, e, r), (aa, cc, uu, vv, _) in quotes.items():
            paid = (u if e >= 6 else v) + (uu if b >= 6 else vv)
            from_b = a*natural(e-1) + c*natural(e-r-int(b < 6))
            from_e = aa*natural(b-1) + cc*natural(b-t-int(e < 6))
            assert 2*(from_b+from_e) <= paid
        for z in range(27):
            for j in range(14):
                assert a*z + c*natural(z-2*j) <= m+p[z][j]
    print(f"{len(quotes)**2} bare and {len(quotes)*27*14} marked comparisons before compression")
    return quotes


def compare(o):
    assert o["j"] == 33 and o["deletion"] >= 0 and min(o["core"], o["core9"], o["coreY"]) >= 0
    assert all(type(v) is int for k, v in o.items() if k not in ("prices", "quotes", "P"))
    tab = json.loads((ROOT / "Order67G11SeventeenTables.json").read_bytes())
    for j in (14, 15, 16, 17):
        rows = tab["rows14"] if j == 14 else tab[str(j)]["rows"]
        prices = [r["floor"] for r in rows if r["s"] == 12]
        assert prices == o["prices"][str(j)] and len(prices) == 7+(j == 17)
    assert len(triangle_rows()[13]) > 67 and triangle_rows()[13][67] == 318
    quotes, p = check_ledgers(o), o["P"]
    colour_max, best = [-10**12]*2, [-10**12]*2
    colours = count = bonuses = 0
    for d, b, k, delta, m0, _ in profiles(13, 67):
        h, q, i = d-b, 66-d+k, int(b >= 6)
        ell = contacts(13, 67, d, b)
        m = m0
        if k+3 <= h:
            m = max(m, min((3*h+1)//2, 2*h-5+(h-3-k)**2))
        w = natural(k*(h-k)-k*delta)//2
        for t in range(b+1):
            if (i+t and q >= 60) or ell > 2*(4*(b-t)+12*t+11*h):
                continue
            small = max(m0, LINK.get((h, k), 0))
            W = t*(t-1+2*i)
            A = 2*((d-1)*b+natural(h*(h-1)//2-small)-W)-ell
            D = 2*(t*(b-1)-W)+i*(16*h-ell)
            colour = 26*(d+b)+4*A+3*D+31*(t-i*b)+448*i
            colour_max[i] = max(colour_max[i], colour)
            colours += 1
            # The same root, with the full link lower bound and mixed prices.
            a, c, u, v, marked = quotes[d, b, t]
            quote = t*u+(b-t)*v-a*ell+c*(4*(17-i-t)-ell)+h*marked
            f = o["prices"][str(max(14, 17-i-t))][min(q, 60)-53]
            first = p[natural(2*b+h-1-delta)][t]
            last = p[natural(2*b+h-1-k)][t]
            cost = h*last
            if k > delta:
                cost = (natural(h*k-2*m)*first+natural(2*m-h*delta)*last)//(k-delta)
            for y in range(h+1):
                deletion = (67-2*d+2*y)*(100*d-33*h)-2*f+134*(w-k)
                value = o["deletion"]*deletion + o["balance"]*(k-y) + quote + cost
                for active in range(1+int(h >= 8 and h-k >= 4)):
                    extra = o["core"]+(h >= 9)*o["core9"]+o["coreY"]*(h+k-y-8)
                    best[i] = max(best[i], value+active*extra)
                    bonuses += active
                    count += 1
    def worst(par):
        return max((67-i)*par[0]+i*par[1] for i in range(18))
    assert colour_max == [422, 697] and worst(colour_max) == 32949 < 26*1272
    print(f"Colourable: {colours} rows, {worst(colour_max)} < {26*1272}")
    total = worst(best)-15*o["core"]-o["core9"]
    assert best == [o["low"], o["high"]] and total == o["population"] == -22868
    print(f"Noncolourable: {count} scores, {bonuses} active trials, maxima {best}, total {total}")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="Regenerate the checked Lean literals")
    args = ap.parse_args()
    src = ROOT / "Order67G11SeventeenCertificate.json"
    obj = json.loads(src.read_bytes())
    print(src.name, sha256(src.read_bytes()).hexdigest())
    file = ROOT / "Order67G11SeventeenData.lean"
    data = render(obj)
    if args.write:
        file.write_text(data, encoding="utf8", newline="\n")
    assert file.read_text("utf-8") == data
    print("Matched", file.name)
    compare(obj)


if __name__ == "__main__":
    main()
