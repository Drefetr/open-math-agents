"""Replay the two classes of mixed contact charges at eighteen highs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11Verify import contacts, profiles, natural

ROOT = Path(__file__).resolve().parent


def render(o):
    def quotes(q):
        ans = []
        for group in q:
            lines = []
            for row in group:
                lines.append("[" + ", ".join("⟨" + ",".join(map(str, v)) + "⟩" for v in row) + "]")
            ans.append("  [" + ",\n   ".join(lines) + "]")
        return "[\n" + ",\n".join(ans) + "]\n"

    body = """import Order67G11FlagTests

/-! Coefficients for the two classes of marked sources. Regenerate with
python Order67G11EighteenVerify.py --write. -/
namespace Erdos151.Order67.G11.Eighteen
set_option maxRecDepth 180000
set_option maxHeartbeats 0
"""
    for f, suffix in enumerate(("Other", "Core")):
        body += f"\ndef quotes{suffix} : List (List (List Quote)) := " + quotes(o["quotes"][f])
        body += f"\ndef ledger{suffix} : List (List Nat) := [\n  " + ",\n  ".join(map(str, o["P"][f])) + "]\n"
    body += "\ndef extra : List (List (List Nat)) := [\n  " + ",\n  ".join(map(str, o["supplement"])) + "]\n"
    body += """
def R : Bool → Quotes := fun f i b t =>
  let rows := if f then quotesCore else quotesOther
  (((rows[b]?).getD [])[i]?.getD [])[t]?.getD default

def I : Supplements := fun i b t => (((extra[b]?).getD [])[i]?.getD [])[t]?.getD 0

def P : Bool → MarkLedger := fun g z t =>
  let rows := if g then ledgerCore else ledgerOther
  ((rows[z]?).getD [])[t]?.getD 0

theorem paidPairs : flagPairs R = true := by decide +kernel
theorem paidMarks : flagMarks R I P = true := by decide +kernel
theorem convexSteps (f : Bool) : mixedSteps (P f) = true := by cases f <;> decide +kernel

#print axioms paidPairs
#print axioms paidMarks
#print axioms convexSteps
"""
    for k in ("deletion", "balance", "core", "low", "high"):
        ty = "Int" if k in ("balance", "low", "high") else "Nat"
        body += f"\ndef {k} : {ty} := {o[k]}\n"
    return body + "\nend Erdos151.Order67.G11.Eighteen\n"


def verify(o):
    assert o["j"] == 33 and o["core9"] == o["coreY"] == 0
    smaller = json.loads((ROOT / "Order67G11SeventeenTables.json").read_bytes())
    full = json.loads((ROOT / "Order67G11EighteenTables.json").read_bytes())
    for cap in (16, 17, 18):
        rows = full["rows"] if cap == 18 else smaller[str(cap)]["rows"]
        assert [r["floor"] for r in rows if r["s"] == 12] == o["prices"][str(cap)]
    assert all(type(o[k]) is int for k in ("deletion", "balance", "core", "low", "high", "population"))
    assert min(o["deletion"], o["core"]) >= 0
    P = o["P"]
    assert len(P) == len(o["quotes"]) == 2
    for ledger in P:
        assert len(ledger) == 27
        assert all(len(row) == 14 and all(type(x) is int and x >= 0 for x in row) for row in ledger)
        for t in range(14):
            for z in range(26):
                assert ledger[z][t] <= ledger[z+1][t]
                if z < 25:
                    assert 2*ledger[z+1][t] <= ledger[z][t]+ledger[z+2][t]
    rows = {}
    for f, classes in enumerate(o["quotes"]):
        assert len(classes) == len(o["supplement"]) == 14
        for b, slots in enumerate(classes):
            assert len(slots) == len(o["supplement"][b]) == (4 if b == 5 else 1)
            for i, entries in enumerate(slots):
                assert len(entries) == b+1
                for t, q in enumerate(entries):
                    assert len(q) == 5 and all(type(x) is int for x in q) and min(q[:2]) >= 0
                    supplement = o["supplement"][b][i][t]
                    assert type(supplement) is int and supplement >= 0
                    rows[f, i, b, t] = (*q, supplement)
    for (f, _, b, t), (a, c, u, v, m, extra) in rows.items():
        for (_, _, e, r), (aa, cc, uu, vv, _, _) in rows.items():
            paid = (u if e >= 6 else v) + (uu if b >= 6 else vv)
            cost = a*natural(e-1)+c*natural(e-r-int(b < 6))+aa*natural(b-1)+cc*natural(b-t-int(e < 6))
            assert 2*cost <= paid
        for g in range(2):
            for z in range(27):
                for j in range(14):
                    assert a*z+c*natural(z-2*j) <= m+extra*f*(1-g)+P[g][z][j]
    print(f"{len(rows)**2} bare and {len(rows)*2*27*14} marked comparisons after compression")
    best, count, active = [-10**12]*2, 0, 0
    for d, b, k, delta, m, _ in profiles(13, 67):
        i, h, q = int(b >= 6), d-b, 66-d+k
        if k+3 <= h:
            m = max(m, min((3*h+1)//2, 2*h-5+(h-3-k)**2))
        w = natural(k*(h-k)-k*delta)//2
        slot = max(0, d-10) if b == 5 else 0
        ell = contacts(13, 67, d, b)
        for t in range(b+1):
            if (t+i >= 2 and q >= 60) or ell > 2*(4*(b-t)+12*t+11*h):
                continue
            floor = o["prices"][str(max(16, 18-t-i))][min(q,60)-53]
            for f in range(1+int(h >= 8 and h-k >= 4)):
                a, c, u, v, M, extra = rows[f,slot,b,t]
                quote = t*u+(b-t)*v-a*ell+c*(4*(18-i-t)-ell)+h*M+f*(h-8)*extra
                D = P[f][natural(2*b+h-1-delta)][t]
                R = P[f][natural(2*b+h-1-k)][t]
                cost = h*R if k <= delta else (natural(h*k-2*m)*D+natural(2*m-h*delta)*R)//(k-delta)
                for y in range(h+1):
                    deletion = (67-2*d+2*y)*(100*d-33*h)-2*floor+134*(w-k)
                    score = o["deletion"]*deletion+o["balance"]*(k-y)+quote+cost+f*o["core"]
                    best[i] = max(best[i], score)
                    count += 1
                    active += f
    total = max((67-i)*best[0]+i*best[1] for i in range(19))-15*o["core"]
    assert best == [o["low"], o["high"]] and total == o["population"] == -13035
    print(f"{count} scores including {active} active trials, maxima {best}, total {total}")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="Regenerate the checked Lean literals")
    args = ap.parse_args()
    src = ROOT / "Order67G11EighteenCertificate.json"
    obj = json.loads(src.read_bytes())
    print(src.name, sha256(src.read_bytes()).hexdigest())
    file = ROOT / "Order67G11EighteenData.lean"
    data = render(obj)
    if args.write:
        file.write_text(data, encoding="utf8", newline="\n")
    assert file.read_text("utf-8") == data
    print("Matched", file.name)
    verify(obj)


if __name__ == "__main__":
    main()
