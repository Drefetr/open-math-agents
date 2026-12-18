"""Integer replay of the two additional contact bounds and all population cases.

Regenerate Lean coefficients with --write. The kernel uses guarded digit
comparisons for the marked charges. This replay compares each entry directly.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from Order67G11Verify import contacts, natural, profiles

ROOT = Path(__file__).resolve().parent


def render_system(cert):
    def rate(p):
        return "⟨⟨" + ",".join(map(str, p[:5])) + "⟩," + ",".join(map(str, p[5:])) + "⟩"

    def rates(group):
        lines = []
        for b in group:
            items = ["[" + ", ".join(map(rate, row)) + "]" for row in b]
            lines.append("  [" + ",\n   ".join(items) + "]")
        return "[\n" + ",\n".join(lines) + "]\n"

    s = ""
    for i, suffix in enumerate(("Other", "Active")):
        s += f"\ndef rates{suffix} : List (List (List Rate)) := " + rates(cert["rates"][i])
        s += f"\ndef prices{suffix} : List (List Nat) := [\n  "
        s += ",\n  ".join(map(str, cert["P"][i])) + "]\n"
    s += """
def R : Rates := fun f i b t =>
  let rows := if f then ratesActive else ratesOther
  (((rows[b]?).getD [])[i]?.getD [])[t]?.getD default

def P : Bool → MarkLedger := fun g z t =>
  let rows := if g then pricesActive else pricesOther
  ((rows[z]?).getD [])[t]?.getD 0
"""
    s += f"\ndef L : Band.System := ⟨{cert['mu']}, {cert['nu']}, R, P⟩\n"
    s += """
theorem paidMarks : marks L = true := by decide +kernel
#print axioms paidMarks
theorem paidPairs : pairs L = true := by decide +kernel
#print axioms paidPairs
theorem steps (f : Bool) : mixedSteps (L.prices f) = true := by cases f <;> decide +kernel
#print axioms steps
"""
    return s


def render(cert, index):
    namespace = f"Erdos151.Order67.G11.Nineteen.Region{index}"
    s = f"""import Order67G11NineteenScan

/-! Contact bounds at nineteen highs when the number of vertices with at least
eleven bare neighbours is in [{cert['xlo']}, {cert['xhi']}] and the critical support has
size in [{cert['rlo']}, {cert['rhi']}]. Regenerate with python Order67G11NineteenVerify.py --write. -/
namespace {namespace}
open Band
set_option maxRecDepth 180000
set_option maxHeartbeats 0
"""
    return s + render_system(cert) + f"""
def cert : Certificate := ⟨L, {cert["deletion"]}, {cert["balance"]}, {cert["theta"]},
  {cert["core"]}, {cert["low"]}, {cert["high"]}⟩

theorem scan_valid : scan cert 19 childTable = true := by decide +kernel
theorem valid : Valid cert 19 childTable := ⟨paidPairs, paidMarks, steps, scan_valid⟩
#print axioms valid
end {namespace}
"""
    return s

def check_charges(o):
    mu, nu = o["mu"], o["nu"]
    assert all(type(v) is int for k, v in o.items() if k not in {"P", "rates"})
    assert min(mu, nu, o["deletion"]) >= 0
    assert len(o["P"]) == len(o["rates"]) == 2
    for ledger in o["P"]:
        assert len(ledger) == 27
        assert all(len(row) == 14 and all(type(x) is int and 0 <= x <= 2**44
                                         for x in row) for row in ledger)
        for t in range(14):
            for z in range(1, 26):
                assert ledger[z+1][t]-ledger[z][t] >= ledger[z][t]-ledger[z-1][t] >= 0
    rows = {}
    for f, group in enumerate(o["rates"]):
        assert len(group) == 14
        for b, slots in enumerate(group):
            assert len(slots) == (4 if b == 5 else 2 if not f and 6 <= b < 13 else 1)
            for j, terms in enumerate(slots):
                assert len(terms) == b+1
                for t, row in enumerate(terms):
                    assert len(row) == 7 and all(type(x) is int for x in row)
                    a, c, U, V, M, W, extra = row
                    assert a >= (mu if b >= 11 else 0) and min(c, extra) >= 0
                    rows[f, j, b, t] = row
                    for g, ledger in enumerate(o["P"]):
                        payment = M + extra*f*(1-g)
                        for z in range(27):
                            for u in range(14):
                                assert a*z+c*natural(z-2*u) <= payment+ledger[z][u]
    for (f, _, b, t), (a, c, U, V, _, W, _) in rows.items():
        for (g, _, e, r), (aa, cc, UU, VV, _, WW, _) in rows.items():
            owe1 = (a+f*nu)*natural(e-1) + c*natural(e-r-int(b < 6))
            owe2 = (aa+g*nu)*natural(b-1) + cc*natural(b-t-int(e < 6))
            paid1 = W if e >= 11 else U if e >= 6 else V
            paid2 = WW if b >= 11 else UU if b >= 6 else VV
            assert 2*(owe1+owe2) <= paid1+paid2
    return rows


def check_profile_scores(o, prices):
    rows = check_charges(o)
    mu, nu, theta = o["mu"], o["nu"], o["theta"]
    best, count, active = [-10**20, -10**20], 0, 0
    for d, b, k, delta, m, _ in profiles(13, 67):
        q, h, i = 66-d+k, d-b, int(b >= 6)
        if k+3 <= h:
            m = max(m, min((3*h+1)//2, 2*h-5+(h-3-k)**2))
        w = natural(k*(h-k)-k*delta)//2
        ell = contacts(13, 67, d, b)
        for t in range(b+1):
            if (i+t >= 2 and q >= 60) or ell > 2*(4*(b-t)+12*t+11*h):
                continue
            cap = min(K for K in prices if K >= 19-i-t)
            floor = prices[cap][min(q,60)-53]
            for f in range(1+int(h >= 8 and h-k >= 4)):
                j = natural(d-10) if b == 5 else int(not f and 6 <= b < 13 and d == 13)
                a, c, U, V, M, W, extra = rows[f, j, b, t]
                other = t*U+(b-t)*V-a*ell+c*(4*(19-i-t)-ell)+h*M+f*(h-8)*extra
                other += max(r*(W-U)+mu*(2*r*(1-r)-4*r*int(b >= 11)) for r in range(t+1))
                other += theta*int(b >= 11)+f*(o["core"]+nu*(8*(2*b+h-8)+22*(h-8)-ell))
                D = o["P"][f][natural(2*b+h-1-delta)][t]
                R = o["P"][f][natural(2*b+h-1-k)][t]
                cost = h*R if k <= delta else (natural(h*k-2*m)*D+natural(2*m-h*delta)*R)//(k-delta)
                for y in range(h+1):
                    deletion = (67-2*d+2*y)*(100*d-33*h)-2*floor+134*(w-k)
                    score = o["deletion"]*deletion+o["balance"]*(k-y)+other+cost
                    best[i] = max(best[i], score)
                    count += 1
                    active += f
    assert best == [o["low"], o["high"]]
    covered = {(x, r) for x in range(o["xlo"], o["xhi"]+1)
               for r in range(o["rlo"], o["rhi"]+1)}
    total = max(48*best[0]+19*best[1]+mu*4*x*(x-1)-theta*x+nu*(4*r*(r-9)-50)-o["core"]*r
                for x, r in covered)
    assert total == o["population"] < 0
    print(f"{len(rows)**2} bare pairs, {len(rows)*2*27*14} marked comparisons, "
          f"{count} profiles including {active} active, maxima {best}, sum <= {total}")
    return covered


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the Lean literals")
    opts = parser.parse_args()
    tables = json.loads((ROOT / "Order67G11NineteenTables.json").read_bytes())
    prices = {}
    for k in (12, 14, 15, 16, 17, 18, 19):
        group = tables[f"{k}_12"]
        assert [r["n"] for r in group] == list(range(53, 61))
        assert all(r["j"] == 33 and r["s"] == 12 for r in group)
        prices[k] = [r["floor"] for r in group]
    path = ROOT / "Order67G11NineteenCertificate.json"
    print(path.name, sha256(path.read_bytes()).hexdigest())
    certs = json.loads(path.read_bytes())
    assert len(certs) == 7
    seen = set()
    for i, cert in enumerate(certs, 1):
        lean = ROOT / f"Order67G11NineteenRegion{i}.lean"
        text = render(cert, i)
        if opts.write:
            lean.write_text(text, encoding="utf-8", newline="\n")
        assert text == lean.read_text("utf-8-sig")
        print(lean.name)
        cases = check_profile_scores(cert, prices)
        assert cases.isdisjoint(seen)
        seen.update(cases)
    assert seen == {(x, r) for x in range(20) for r in range(15, 68)}
    print(f"Verified all {len(seen)} population cases at exactly nineteen high vertices.")


if __name__ == "__main__":
    main()
