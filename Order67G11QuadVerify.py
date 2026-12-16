"""Check the eight certificates for 26 highs and exactly four heavy vertices.

A heavy vertex has bare degree at least eleven. Charge each missing
pure-ten contact at its heavy endpoint, using capacity five at bare
degree eleven and two at bare degree twelve. A separate improvement
applies to raw supply at degree thirteen and bare degree at least nine.

A common rate prices reverse excess. Every degree-thirteen low
vertex pays one unit or forces at least six units of reverse
excess at the repair vertices. The graph argument supplies this
dichotomy. This program checks the resulting integer inequalities.

For a vertex with ten neighbours, all bare and at most six high,
the graph proof gives a clipped charge of at least 126 or a
lower bound of 29 on the sum of max(0, d-10-t) over low vertices.
The small-core case also prices bare degrees ten, twelve and thirteen.

Run with --write to regenerate the Lean proof modules.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11TriangleSeven import seven_rows
from Order67G11TwentyFourVerify import check_charges, pure, upper_degree
from Order67G11TwentyFiveVerify import REQUIREMENTS, TERMS, base_text, system_text
from Order67G11Verify import contacts, natural, profiles


ROOT = Path(__file__).resolve().parent
GROUPS = ("Small4", "M0", "N0", "L0", "E0", "COL0", "Small4", "N0")
SMALL = (60, 0, 159, 84, 90, 232092, 0, 0, False)


def check_transfers(o):
    rows = check_charges({k: v for k, v in o.items() if k not in {"group", "beta"}})
    assert len(o["beta"]) == 14 and o["rho"] >= 0
    for b, row in enumerate(o["beta"]):
        assert len(row) == b+1
        assert all(type(v) is int and 0 <= v <= o["cap"] for v in row)
    for (f, j, b, t), (a, c, U, V, _, W, _) in rows.items():
        assert b >= 6 or c >= o["cap"]
        if b <= 8 and not pure(f, j, b):
            assert o["rho"] <= a+c
        betax = o["beta"][b][t] if b >= 6 else 0
        for (g, k, e, r), (aa, cc, UU, VV, _, WW, _) in rows.items():
            betay = o["beta"][e][r] if e >= 6 else 0
            owed1 = a*natural(e-1) + c*natural(e-r-int(b < 6)) + betax*natural(upper_degree(g,k,e)-r)
            owed2 = aa*natural(b-1) + cc*natural(b-t-int(e < 6)) + betay*natural(upper_degree(f,j,b)-t)
            paid1 = W if e >= 11 else U if e >= 6 else V
            paid2 = WW if b >= 11 else UU if b >= 6 else VV
            assert 2*(owed1+owed2) <= paid1+paid2
    return rows


def verify(o):
    highs, lows = 26, 41
    colour = o["group"] == "COL0"
    small = o["group"] == "Small4"
    rows = check_transfers(o)
    assert o["xlo"] == o["xhi"] == 4
    assert o["zRate"] >= 0 and o["strong10"] in (0, 1)
    assert o["credit"] == max(rows[0, 1, 10, t][0] for t in range(11))
    assert o["scale"] > 0 and min(o["outside"], o["core"]) >= 0
    assert all(not f or v[6] >= o["outside"] for (f, _, _, _), v in rows.items())
    # The small-core requirement already includes its degree correction.
    assert o["nu"] == o["tri"] == o["odd"] == o["square"] == o["colour"] == 0
    if colour:
        assert o["scale"] == o["weight"]
        assert o["required"] == 12 * 326 * o["weight"]
        assert all(o[k] == 0 for k in ("energy", "excess", "mass", "short",
                                      "core", "miss", "outside"))
        triangle = seven_rows()[12]
        triangle[57:59] = [240, 252]
    else:
        req = SMALL if small else REQUIREMENTS[o["group"]]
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
            if (b+k >= 11 and b-t > 6) or (b+k >= 12 and b-t > 5):
                continue
            initial = contacts(13, 67, d, b)
            floor = 124 if d == b == 10 else initial
            clipped = (126 if d == b == 10 and t <= 6 and o["strong10"] else
                       146 if d == b == 11 else 166 if d == b == 12 else floor)
            if initial > 2*(4*(b-t)+12*t+11*h):
                continue
            u = min(13, t+2*high)
            active = not colour and h >= 8 and h-k >= 4
            for f in range(1 + int(active)):
                if f and h == 8 and b == 5 and t <= 2:
                    continue
                j = natural(d-10) if b == 5 else int(not f and 6 <= b < 13 and d == b)
                a, c, U, V, M, W, extra = rows[f, j, b, t]
                z = t*U+(b-t)*V-a*floor+c*(4*(highs-high-t)-clipped)+h*M
                if small:
                    z -= 45*o["scale"]*{10: 1, 12: 2, 13: 4}.get(b, 0)
                if not high:
                    z += o["zRate"]*natural(d-10-t)
                if high:
                    z -= 4*o["beta"][b][t]*(lows-d+t)
                elif d == 13:
                    z -= min(a+c-o["rho"], 2*a, 6*o["rho"])
                z += max(r*(W-U)+o["mu"]*(2*r*(1-r)-4*r*int(b >= 11))
                         for r in range(t+1))
                if d == 13 and b >= 9:
                    # The heavy-pair payment uses the original contact floor.
                    z -= 4*(a-(o["mu"] if b >= 11 else 0))
                z += 4*o["credit"]*(5 if b == 11 else 2 if b == 12 else 0)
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
    assert counts == [6800, 0 if colour else 1631]
    value = (lows*best[0] + highs*best[1] + 4*o["mu"]*4*3 - 4*o["theta"]
             - 21*o["core"] - 8*o["outside"] - o["required"] - 29*o["zRate"])
    assert value == o["population"] < 0
    return counts, value


def render(index, o):
    namespace = f"Erdos151.Order67.G11.Quad.Region{index}"
    colour = o["group"] == "COL0"
    small = str(o["group"] == "Small4").lower()
    strong = str(bool(o["strong10"])).lower()
    scan = "ColourScan" if colour else "Scan"
    if colour:
        cert = f'def cert : TwentyFive.Colour.Offer := ⟨{base_text(o)}, rebate, {o["weight"]}, 0⟩'
        population = f"Quad.Colour.population 26 cert zRate 4 326 78"
        checks = f"""theorem steps (f : Bool) : mixedSteps (L.prices f) = true := by
  change mixedSteps (L.prices false) = true
  decide +kernel
theorem scan_valid : Quad.Colour.scan 26 cert rho zRate {strong} = true := by decide +kernel
theorem valid : Quad.Colour.Valid 26 cert rho zRate {strong} :=
  ⟨paidPairs, paidMarks, steps, scan_valid, rfl⟩"""
    else:
        req = "req" + o["group"]
        cert = (f'def cert : TwentyFive.Offer := ⟨{base_text(o)}, {o["scale"]}, rebate,\n'
                f'  {o["outside"]}, 0, 0, {o["miss"]}⟩')
        population = f"Quad.population 26 cert zRate {req} 4"
        checks = f"""theorem steps (f : Bool) : mixedSteps (L.prices f) = true := by
  cases f <;> decide +kernel
theorem scan_valid : Quad.scan 26 cert rho zRate {req} {small} {strong} = true := by decide +kernel
theorem valid : Quad.Valid 26 cert rho zRate {req} {small} {strong} :=
  ⟨paidPairs, paidMarks, steps, scan_valid, rfl, by decide, by decide +kernel,
    by decide, by decide, by decide⟩"""
    negative = f"theorem negative : {population} < 0 := by decide +kernel"
    return f"""import Order67G11Quad{scan}

/-! Kernel checks for {o["group"]} with 26 highs and exactly four heavy vertices.
Regenerate with python Order67G11QuadVerify.py --write. -/
namespace {namespace}
open Band TwentyFive
set_option maxRecDepth 240000
set_option maxHeartbeats 0
{system_text(o, identical_prices=colour)}
{cert}

def rho : Nat := {o["rho"]}
def zRate : Nat := {o["zRate"]}

theorem paidMarks : TwentyFour.Clip.marks L = true := by decide +kernel
theorem paidPairs : Triple.checkPairs L rebate rho = true := by decide +kernel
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
    source = ROOT / "Order67G11QuadCertificate.json"
    data = source.read_bytes()
    print(source.name, sha256(data).hexdigest())
    certs = json.loads(data)
    assert tuple(o["group"] for o in certs) == GROUPS
    for index, o in enumerate(certs, 1):
        assert o["strong10"] == int(index in (1, 3))
        assert index > 6 or o["zRate"] == 0
        counts, value = verify(o)
        path = ROOT / f"Order67G11QuadRegion{index}.lean"
        text = render(index, o)
        if args.write:
            path.write_text(text, encoding="utf-8", newline="\n")
        assert path.read_text(encoding="utf-8") == text, path.name
        print(o["group"], counts, value)
    print("Verified all eight certificates and their Lean modules.")


if __name__ == "__main__":
    main()
