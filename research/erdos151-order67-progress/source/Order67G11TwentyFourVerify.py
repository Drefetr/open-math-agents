"""Replay and render the twenty-four-high population certificates.

The five alternatives are supplied by the graph argument. For each we
check all signed marked charges, directed bare-edge charges, local maxima
and heavy-vertex counts using integer arithmetic. This stage uses no child
prices. Run with --write to regenerate the Lean certificates.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11Verify import contacts, natural, profiles
from Order67G11NineteenVerify import render_system

ROOT = Path(__file__).resolve().parent
REQUIREMENTS = {
    "A": (25, 0, 93, 30, 18, 97338),
    "B": (30, 69, 36, 54, 54, 119418),
    "C": (25, 39, 60, 51, 45, 99396),
    "D": (30, 60, 108, 51, 66, 122478),
    "E": (0, 3, 0, 0, 0, 300),
}


def render(cert, index):
    ns = f"Erdos151.Order67.G11.TwentyFour.Region{index}"
    req = "req" + cert["group"]
    beta = ",\n  ".join(map(str, cert["beta"]))
    # Keep the common rate format, then check signed clipping and pure rebates.
    common, marker, _ = render_system(cert).partition("theorem paidPairs")
    assert marker and "paidMarks : marks L" in common
    common = common.replace("paidMarks : marks L", "paidMarks : Clip.marks L")
    return f"""import Order67G11TwentyFourScan

/-! Verified offer for lower bound {cert['group']} with {cert['xlo']} to {cert['xhi']} heavy vertices.
Regenerate with python Order67G11TwentyFourVerify.py --write. -/
namespace {ns}
open Band
set_option maxRecDepth 180000
set_option maxHeartbeats 0
{common}
def betaValues : List (List Nat) := [
  {beta}]

def rebate : Pure.Rebate := ⟨{cert['cap']}, fun b t =>
  ((betaValues[b]?).getD [])[t]?.getD 0⟩

theorem paidPairs : Pure.checkPairs L rebate = true := by decide +kernel
#print axioms paidPairs
theorem steps (f : Bool) : mixedSteps (L.prices f) = true := by cases f <;> decide +kernel
#print axioms steps

def cert : TwentyFour.Offer := ⟨⟨L, {cert['deletion']}, {cert['balance']}, {cert['theta']},
  {cert['core']}, {cert['low']}, {cert['high']}⟩, {cert['scale']}, {cert['star']}, rebate⟩

theorem scan_valid : TwentyFour.scan cert {req} = true := by decide +kernel
theorem valid : TwentyFour.Valid cert {req} :=
  ⟨paidPairs, paidMarks, steps, scan_valid, rfl, by decide⟩
#print axioms valid
end {ns}
"""


def render_cases(certs):
    imports = "\n".join(f"import Order67G11TwentyFourRegion{i}" for i in range(1, len(certs)+1))
    text = imports + """

/-! Each lower bound has offers for all possible heavy-vertex counts.
Regenerate with python Order67G11TwentyFourVerify.py --write. -/
namespace Erdos151.Order67.G11.TwentyFour

def Covered (r : Requirement) : Prop :=
  ∀ x : Nat, x ≤ 24 → ∃ T, Valid T r ∧ population T r x < 0

theorem of_offers {r : Requirement} (S : List Offer) (valid : ∀ T ∈ S, Valid T r)
    (check : (List.range 25).all fun x => S.any (fun T =>
      decide (population T r x < 0))) : Covered r := by
  intro x hx
  obtain ⟨T,hT,neg⟩ := List.any_eq_true.mp (checked_entry check hx)
  exact ⟨T,valid T hT,of_decide_eq_true neg⟩

set_option maxRecDepth 180000
set_option maxHeartbeats 0
"""
    for group in REQUIREMENTS:
        ids = [i for i, cert in enumerate(certs, 1) if cert["group"] == group]
        assert ids
        offers = ", ".join(f"Region{i}.cert" for i in ids)
        cases = "|".join("rfl" for _ in ids)
        text += f"""
theorem covers{group} : Covered req{group} := by
  apply of_offers [{offers}]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with {cases}
"""
        text += "".join(f"    · exact Region{i}.valid\n" for i in ids)
        text += "  · decide +kernel\n"
    text += "\n" + "".join(f"#print axioms covers{group}\n" for group in REQUIREMENTS)
    return text + "end Erdos151.Order67.G11.TwentyFour\n"


def pure(f, j, b):
    return not f and b >= 6 and (b == 13 or j == 1)


def upper_degree(f, j, b):
    return j+10 if b == 5 else b if pure(f, j, b) else 13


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
                        assert 26*(a+c) + natural(-payment) < 2**47
                        assert natural(payment) + 2**44 + 26*c < 2**47
                        for z in range(27):
                            for u in range(14):
                                # Both sides fit the packed guard, including z < 2*u.
                                assert a*z+c*(z-2*u) <= payment+ledger[z][u]
    return rows


def check_rebates(o):
    rows = check_charges({k: v for k, v in o.items() if k not in {"group", "beta"}})
    assert len(o["beta"]) == 14
    for b, prices in enumerate(o["beta"]):
        assert len(prices) == b+1
        assert all(type(x) is int and 0 <= x <= o["cap"] for x in prices)
    for (f, j, b, t), (a, c, U, V, M, W, extra) in rows.items():
        beta = o["beta"][b][t] if pure(f, j, b) else 0
        assert b >= 6 or c >= o["cap"]
        for (g, k, e, r), (aa, cc, UU, VV, _, WW, _) in rows.items():
            other = o["beta"][e][r] if pure(g, k, e) else 0
            owe1 = a*natural(e-1) + c*natural(e-r-int(b < 6)) + beta*natural(upper_degree(g,k,e)-r)
            owe2 = aa*natural(b-1) + cc*natural(b-t-int(e < 6)) + other*natural(upper_degree(f,j,b)-t)
            paid1 = W if e >= 11 else U if e >= 6 else V
            paid2 = WW if b >= 11 else UU if b >= 6 else VV
            assert 2*(owe1+owe2) <= paid1+paid2
    return rows


def check_profile_scores(o):
    assert o["deletion"] == 0 and 0 <= o["xlo"] <= o["xhi"] <= 24
    rows = check_rebates(o)
    g, scale = o["group"], o["scale"]
    assert min(o["star"], scale, o["core"]) >= 0 and o["nu"] == 0
    terms = ("weight", "energy", "excess", "mass", "short", "required")
    assert tuple(o[u] for u in terms) == tuple(scale*c for c in REQUIREMENTS[g])
    mu, nu, theta = o["mu"], o["nu"], o["theta"]
    best, count, active = [-10**20, -10**20], 0, 0
    for d, b, k, delta, m, _ in profiles(13, 67):
        h, i = d-b, int(b >= 6)
        if not k:
            # Lean's (h-2)/k+1 gives one for the empty link.
            assert h == 0
            delta = 1
        if k+3 <= h:
            moment = (h*(h-1+3*k) + 2*(k+3)-1)//(2*(k+3))
            three = max((3*h+1)//2, 3*k, moment)
            m = max(m, min(three, 2*h-5+(h-3-k)**2))
        basic = contacts(13, 67, d, b)
        ell = {11: 146, 12: 164}.get(d, basic) if d == b else basic
        for t in range(b+1):
            if ell > 2*(4*(b-t)+12*t+11*h):
                continue
            if (b+k >= 11 and b-t >= 7) or (b+k >= 12 and b-t >= 6):
                continue
            u = min(13, t+2*i)
            for f in range(1+int(h >= 8 and h-k >= 4)):
                if f and h == 8 and b == 5 and t <= 2:
                    continue
                j = natural(d-10) if b == 5 else int(not f and 6 <= b < 13 and d == b)
                a, c, U, V, M, W, extra = rows[f, j, b, t]
                other = t*U+(b-t)*V-a*ell+c*(4*(24-i-t)-ell)+h*M+f*(h-8)*extra
                if pure(f, j, b):
                    other -= 4*o["beta"][b][t]*(43-b+t)
                other += max(r*(W-U)+mu*(2*r*(1-r)-4*r*int(b >= 11)) for r in range(t+1))
                other += theta*int(b >= 11)+f*(o["core"]+nu*(8*(2*b+h-8)+22*(h-8)-ell))
                D = o["P"][f][natural(2*b+h-1-delta)][u]
                R = o["P"][f][natural(2*b+h-1-k)][u]
                cost = h*R if k <= delta else (natural(h*k-2*m)*D+natural(2*m-h*delta)*R)//(k-delta)
                demand = natural(basic//2-4*(b-t)-12*t-3*h-21) if h == k+1 else 0
                other += o["star"]*(h*natural(b-5) - demand)
                bonus = (3*natural(h-3) if k+1 == h else 0) + 2*int(h == 2)
                other += o["weight"]*(3*(d+b)-bonus)
                if f:
                    other += o["energy"]*natural(h-7) + o["excess"]*natural(h-8)
                    other += o["mass"]*int(h >= 9) + o["short"]*(5-b)
                for y in range(h+1):
                    score = o["balance"]*(k-y)+other+cost
                    best[i] = max(best[i], score)
                    count += 1
                    active += f
    assert (count, active) == (8431, 1631)
    assert best == [o["low"], o["high"]]
    covered = {(g, x) for x in range(o["xlo"], o["xhi"]+1)}
    total = max(43*best[0]+24*best[1]+mu*4*x*(x-1)-theta*x-o["core"]*21-o["required"]
                for _, x in covered)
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
    path = ROOT / "Order67G11TwentyFour.json"
    raw = path.read_bytes()
    print(path.name, sha256(raw).hexdigest())
    certs = json.loads(raw)
    seen = set()
    modules = {}
    for i, cert in enumerate(certs, 1):
        lean = ROOT / f"Order67G11TwentyFourRegion{i}.lean"
        print(lean.name)
        cases = check_profile_scores(cert)
        assert cases.isdisjoint(seen)
        seen.update(cases)
        modules[lean] = render(cert, i)
    assert seen == {(g, x) for g in REQUIREMENTS for x in range(25)}
    modules[ROOT / "Order67G11TwentyFourCases.lean"] = render_cases(certs)
    for lean, text in modules.items():
        if opts.write:
            lean.write_text(text, encoding="utf-8", newline="\n")
        assert text == lean.read_text("utf-8-sig"), lean.name
    print(f"Verified all {len(seen)} population cases at exactly twenty-four high vertices.")


if __name__ == "__main__":
    main()
