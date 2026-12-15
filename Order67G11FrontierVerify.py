"""Check and render the two original-graph frontier families.

The first family covers 26 highs and at most one bare degree of at least 11.
The second covers 26 to 29 highs with degree plus bare degree at most 21 at every vertex.
It uses a single scan at 29 highs.

Run with --write to regenerate all fourteen Lean modules.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11TriangleSeven import seven_rows
from Order67G11TwentyFourVerify import check_rebates, pure
from Order67G11TwentyFiveVerify import REQUIREMENTS, TERMS, base_text, system_text
from Order67G11Verify import contacts, natural, profiles


ROOT = Path(__file__).resolve().parent
GROUPS = ("W0", "NO0", "M0", "N0", "L0", "E0", "COL0")


def contact_floors(d, b, t, rank):
    if d == b == 10:
        if rank:
            return 124, 124
        return 120, (124 if t <= 6 else 122)
    basic = contacts(13, 67, d, b)
    return basic, basic


def verify(o, rank):
    highs = 29 if rank else 26
    lows = 67-highs
    colour = o["group"] == "COL0"
    rows = check_rebates(o)
    assert o["xlo"] == 0 and o["xhi"] == int(not rank)
    assert o["scale"] > 0 and min(o["outside"], o["core"]) >= 0
    assert all(not f or v[6] >= o["outside"] for (f, _, _, _), v in rows.items())
    # These offers work even without any upper bounds on the degree weights.
    assert o["mu"] == o["nu"] == o["tri"] == o["odd"] == o["square"] == o["colour"] == 0
    if colour:
        assert o["scale"] == o["weight"]
        assert o["required"] == 12 * 326 * o["weight"]
        assert all(o[k] == 0 for k in ("energy", "excess", "mass", "short",
                                      "core", "miss", "outside"))
        triangle = seven_rows()[12]
        triangle[57:59] = [240, 252]
    else:
        req = REQUIREMENTS[o["group"]]
        assert o["deletion"] == 0
        assert tuple(o[k] for k in TERMS) == tuple(o["scale"]*a for a in req[:6])
        assert req[8] or o["miss"] == 0

    counts, best = [0, 0], [None, None]
    for d, b, k, delta, m, _ in profiles(13, 67):
        h, high = d-b, int(b >= 6)
        if k == 0:
            assert h == 0
            delta = 1
        if k+3 <= h:
            moment = (h*(h-1+3*k) + 2*(k+3)-1)//(2*(k+3))
            m = max(m, min(max((3*h+1)//2, 3*k, moment), 2*h-5+(h-3-k)**2))
        assert h*delta <= 2*m <= h*k
        w = natural(k*(h-k)-k*delta)//2
        bonus = (3*natural(h-3) if k+1 == h else 0) + 2*int(h == 2)
        for t in range(b+1):
            if rank and d+b > 21:
                continue
            if not rank and ((b+k >= 11 and b-t > 6) or (b+k >= 12 and b-t > 5)):
                continue
            raw, clipped = contact_floors(d, b, t, rank)
            assert raw <= clipped
            if raw > 2*(4*(b-t)+12*t+11*h):
                continue
            u = min(13, t+2*high)
            active = not colour and h >= 8 and h-k >= 4
            for f in range(1 + int(active)):
                if f and h == 8 and b == 5 and t <= 2:
                    continue
                j = natural(d-10) if b == 5 else int(not f and 6 <= b < 13 and d == b)
                a, c, U, V, M, W, extra = rows[f, j, b, t]
                z = t*U+(b-t)*V-a*raw+c*(4*(highs-high-t)-clipped)+h*M
                if pure(f, j, b):
                    z -= 4*o["beta"][b][t]*(lows-b+t)
                z += max(r*(W-U)+o["mu"]*(2*r*(1-r)-4*r*int(b >= 11))
                         for r in range(t+1))
                left = o["P"][f][natural(2*b+h-1-delta)][u]
                right = o["P"][f][natural(2*b+h-1-k)][u]
                z += h*right if k <= delta else (
                    (h*k-2*m)*left+(2*m-h*delta)*right)//(k-delta)
                z += o["theta"]*int(b >= 11) + o["weight"]*(3*(d+b)-bonus)
                if f:
                    z += o["core"]+(h-8)*extra
                    z += o["energy"]*(h-7)+o["excess"]*(h-8)
                    z += o["mass"]*int(h >= 9)+o["short"]*(5-b)
                    z += o["miss"]*int(d == 13 and b == 5 and t == 3)
                for y in range(h+1):
                    score = z+o["balance"]*(k-y)
                    if colour:
                        score += o["deletion"]*((67-2*d+2*y)*(100*d-50*h)
                                                - 200*triangle[66-d+k]+100*(w-k))
                    if best[high] is None or score > best[high]:
                        best[high] = score
                    counts[f] += 1
    assert best == [o["low"], o["high"]]
    assert counts == [6715 if rank else 6800, 0 if colour else 1631]
    # Each high count in the rank interval uses the same two maxima.
    # At fixed b,t the clipped contribution is increasing in the high
    # count, and the nonnegative rebate is subtracted for fewer lows.
    values = [(67-K)*best[0] + K*best[1] - o["theta"]*x
              - 21*o["core"] - 8*o["outside"] - o["required"]
              for K in range(26, highs+1) for x in range(o["xhi"]+1)]
    assert max(values) == o["population"] < 0
    return counts, values


def render(index, o, rank):
    scope = "Frontier.Rank" if rank else "Frontier"
    prefix = scope.replace(".", "")
    namespace = f"Erdos151.Order67.G11.{scope}.Region{index}"
    n = 29 if rank else 26
    k = "K" if rank else "26"
    x = "0" if rank else "x"
    description = ("26 to 29 highs with degree plus bare degree at most 21 at every vertex" if rank else
                   "26 highs and at most one vertex of bare degree at least eleven")
    colour = o["group"] == "COL0"
    scan = "ColourScan" if colour else "Scan"
    if colour:
        cert = f'def cert : TwentyFive.Colour.Offer := ⟨{base_text(o)}, rebate, {o["weight"]}, 0⟩'
        population = f"{scope}.Colour.population {k} cert {x} 326 78"
        checks = f"""theorem steps (f : Bool) : mixedSteps (L.prices f) = true := by
  change mixedSteps (L.prices false) = true
  decide +kernel
theorem scan_valid : {scope}.Colour.scan {n} cert = true := by decide +kernel
theorem valid : {scope}.Colour.Valid {n} cert :=
  ⟨paidPairs, paidMarks, steps, scan_valid, rfl⟩"""
    else:
        req = "req" + o["group"]
        cert = (f'def cert : TwentyFive.Offer := ⟨{base_text(o)}, {o["scale"]}, rebate,\n'
                f'  {o["outside"]}, 0, 0, {o["miss"]}⟩')
        population = f"{scope}.population {k} cert {req} {x}"
        checks = f"""theorem steps (f : Bool) : mixedSteps (L.prices f) = true := by
  cases f <;> decide +kernel
theorem scan_valid : {scope}.scan {n} cert {req} = true := by decide +kernel
theorem valid : {scope}.Valid {n} cert {req} :=
  ⟨paidPairs, paidMarks, steps, scan_valid, rfl, by decide, by decide +kernel,
    by decide, by decide, by decide⟩"""
    if rank:
        negative = f"""theorem negative (K : Nat) (lo : 26 ≤ K) (hi : K ≤ 29) :
    {population} < 0 := by
  have h : K = 26 ∨ K = 27 ∨ K = 28 ∨ K = 29 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel"""
    else:
        negative = f"""theorem negative (x : Nat) (hx : x ≤ 1) : {population} < 0 := by
  have h : x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl <;> decide +kernel"""
    return f"""import Order67G11{prefix}{scan}

/-! Kernel checks for {o["group"]} with {description}.
Regenerate with python Order67G11FrontierVerify.py --write. -/
namespace {namespace}
open Band TwentyFive
set_option maxRecDepth 240000
set_option maxHeartbeats 0
{system_text(o, identical_prices=colour)}
{cert}

theorem paidMarks : TwentyFour.Clip.marks L = true := by decide +kernel
theorem paidPairs : Pure.checkPairs L rebate = true := by decide +kernel
{checks}

{negative}

#print axioms valid
#print axioms negative
end {namespace}
"""


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate Lean regions")
    args = parser.parse_args()
    for rank in (False, True):
        prefix = "Order67G11FrontierRank" if rank else "Order67G11Frontier"
        source = ROOT / f"{prefix}Certificate.json"
        data = source.read_bytes()
        print(source.name, sha256(data).hexdigest())
        certs = json.loads(data)
        assert tuple(o["group"] for o in certs) == GROUPS
        for index, o in enumerate(certs, 1):
            counts, values = verify(o, rank)
            path = ROOT / f"{prefix}Region{index}.lean"
            text = render(index, o, rank)
            if args.write:
                path.write_text(text, encoding="utf-8", newline="\n")
            assert path.read_text(encoding="utf-8") == text, path.name
            print(o["group"], counts, values)
    print("Verified both frontier families and all fourteen Lean regions.")


if __name__ == "__main__":
    main()
