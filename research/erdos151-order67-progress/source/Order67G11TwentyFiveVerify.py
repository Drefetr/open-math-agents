"""Replay the population certificates for the noncolourable branch at 25 highs.

The structural argument supplies the alternatives in REQUIREMENTS. This
program checks their integer offers against the full local domain. Use
--write to regenerate the Lean literals, or omit it to check the files.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11NineteenVerify import render_system
from Order67G11TwentyFourVerify import check_rebates, pure
from Order67G11Verify import contacts, natural, profiles


ROOT = Path(__file__).resolve().parent
NAMESPACE = "Erdos151.Order67.G11.TwentyFive"
TERMS = ("weight", "energy", "excess", "mass", "short", "required")
TRI = [0]*10 + [1, 3, 6, 9]
SQUARE = [0]*10 + [1, 4, 9, 14]

# Each tuple gives the six local coefficients, the two book caps and
# the condition that no active (d,b,t) = (13,5,3) vertex is present.
# A zero cap disables its book term.
REQUIREMENTS = {
    **{f"W{i}": (10, 0, 42, 15, 0, 3*(10*(36+4*(312+i))+137), cap, 0, False)
       for i, cap in enumerate((53, 70, 0))},
    **{f"NO{i}": (42, 0, 63, 0, 24, 126*(40+4*(312+i)), cap, 0, True)
       for i, cap in enumerate((59, 76, 0))},
    "M0": (100, 126, 165, 144, 246, 394812, 0, 60, False),
    "M1": (100, 126, 165, 144, 246, 396012, 0, 0, False),
    "N0": (100, 186, 270, 249, 189, 402060, 0, 60, False),
    "N1": (100, 186, 270, 249, 189, 403260, 0, 0, False),
    "L0": (30, 60, 108, 51, 66, 122478, 0, 0, False),
    "E0": (0, 3, 0, 0, 0, 300, 0, 0, False),
}


def floors(d, b, t):
    basic = contacts(13, 67, d, b)
    if d != b:
        return basic, basic
    if b == 10:
        return (124 if t <= 4 else 122), (124 if t <= 6 else 122)
    if b == 11:
        return 146, (148 if t <= 6 else 146)
    if b == 12:
        return 164, 166
    return basic, basic


def local_maxima(o, triangle=None):
    """Enumerate every root, marking status, retained size and received count."""
    rows = check_rebates(o)
    assert o["nu"] == 0
    assert min(o["outside"], o["core"], o["tri"], o["odd"], o["square"]) >= 0
    assert all(not f or v[6] >= o["outside"] for (f, _, _, _), v in rows.items())
    best = [None, None]
    counts = [0, 0]
    for d, b, k, delta, m, _ in profiles(13, 67):
        h, high = d-b, int(b >= 6)
        if k == 0:
            assert h == 0
            delta = 1
        if k+3 <= h:
            moment = (h*(h-1+3*k) + 2*(k+3)-1)//(2*(k+3))
            m = max(m, min(max((3*h+1)//2, 3*k, moment), 2*h-5+(h-3-k)**2))
        assert h*delta <= 2*m <= h*k
        w = natural(k*(h-k) - k*delta)//2
        bonus = (3*natural(h-3) if k+1 == h else 0) + 2*int(h == 2)
        for t in range(b+1):
            if (b+k >= 11 and b-t > 6) or (b+k >= 12 and b-t > 5):
                continue
            raw, clipped = floors(d, b, t)
            if raw > 2*(4*(b-t)+12*t+11*h):
                continue
            u = min(13, t+2*high)
            active = triangle is None and 8 <= h and 4 <= h-k
            for f in range(1 + int(active)):
                if f and h == 8 and b == 5 and t <= 2:
                    continue
                j = natural(d-10) if b == 5 else int(not f and 6 <= b < 13 and d == b)
                a, c, U, V, M, W, extra = rows[f, j, b, t]
                z = t*U+(b-t)*V-a*raw+c*(4*(25-high-t)-clipped)+h*M
                if pure(f, j, b):
                    z -= 4*o["beta"][b][t]*(42-b+t)
                z += max(r*(W-U)+o["mu"]*(2*r*(1-r)-4*r*int(b >= 11))
                         for r in range(t+1))
                left = o["P"][f][natural(2*b+h-1-delta)][u]
                right = o["P"][f][natural(2*b+h-1-k)][u]
                z += h*right if k <= delta else (
                    (h*k-2*m)*left+(2*m-h*delta)*right)//(k-delta)
                z += o["theta"]*int(b >= 11) + o["weight"]*(3*(d+b)-bonus)
                z -= o["odd"]*natural(2*b-19)+o["tri"]*TRI[b]+o["square"]*SQUARE[b]
                if f:
                    z += o["core"]+(h-8)*extra
                    z += o["energy"]*(h-7)+o["excess"]*(h-8)
                    z += o["mass"]*int(h >= 9)+o["short"]*(5-b)
                    z += o["miss"]*int(d == 13 and b == 5 and t == 3)
                for y in range(h+1):
                    score = z+o["balance"]*(k-y)
                    if triangle is not None:
                        score += o["deletion"]*((67-2*d+2*y)*(100*d-50*h)
                                                - 200*triangle[66-d+k]+100*(w-k))
                    if best[high] is None or score > best[high]:
                        best[high] = score
                    counts[f] += 1
    assert best == [o["low"], o["high"]], (best, o["low"], o["high"])
    assert counts == [6800, 1631 if triangle is None else 0]
    return counts


def verify_population(o, book_cost):
    assert 0 <= o["xlo"] <= o["xhi"] <= 25
    values = [42*o["low"] + 25*o["high"] + 4*o["mu"]*x*(x-1) - o["theta"]*x
              - 21*o["core"] - 8*o["outside"] + book_cost - o["required"]
              for x in range(o["xlo"], o["xhi"]+1)]
    assert max(values) == o["population"] < 0
    return {(o["group"], x) for x in range(o["xlo"], o["xhi"]+1)}


def verify(o):
    req = REQUIREMENTS[o["group"]]
    assert o["scale"] > 0 and o["deletion"] == o["colour"] == o["square"] == 0
    assert tuple(o[t] for t in TERMS) == tuple(o["scale"]*a for a in req[:6])
    tri_cap, odd_cap, no_hit = req[6:]
    assert tri_cap or o["tri"] == 0
    assert odd_cap or o["odd"] == 0
    assert no_hit or o["miss"] == 0
    counts = local_maxima(o)
    return counts, verify_population(o, tri_cap*o["tri"]+odd_cap*o["odd"])


def system_text(o, identical_prices=False):
    common, marker, _ = render_system(o).partition("theorem paidMarks")
    assert marker
    if identical_prices:
        assert o["P"][0] == o["P"][1]
        common = (common[:common.index("def pricesActive")] +
                  common[common.index("def R : Rates"):])
        common = common.replace("fun g z t =>", "fun _ z t =>")
        common = common.replace("if g then pricesActive else pricesOther", "pricesOther")
    beta = ",\n  ".join(map(str, o["beta"]))
    return common + f"""
def betaValues : List (List Nat) := [
  {beta}]

def rebate : Pure.Rebate := ⟨{o["cap"]}, fun b t =>
  ((betaValues[b]?).getD [])[t]?.getD 0⟩
"""


def base_text(o):
    return (f'⟨L, {o["deletion"]}, {o["balance"]}, {o["theta"]}, '
            f'{o["core"]}, {o["low"]}, {o["high"]}⟩')


def requirements_text():
    lines = ["import Order67G11TwentyFiveSpec", "",
             "/-! Population lower bounds for the twenty-five-high case. -/",
             f"namespace {NAMESPACE}", ""]
    for group, req in REQUIREMENTS.items():
        fields = ", ".join(str(x).lower() for x in req)
        lines.append(f"def req{group} : Requirement := ⟨{fields}⟩")
    return "\n".join(lines + ["", f"end {NAMESPACE}", ""])


def data_text(certs):
    lines = ["import Order67G11TwentyFiveRequirements", "",
             "/-! Regenerate with python Order67G11TwentyFiveVerify.py --write. -/",
             f"namespace {NAMESPACE}", "open Band", "set_option maxRecDepth 180000", ""]
    for j, o in enumerate(certs, 1):
        lines += [f'-- {o["group"]}, X from {o["xlo"]} to {o["xhi"]}.',
                  f"namespace Region{j}", system_text(o),
                  f'def cert : Offer := ⟨{base_text(o)}, {o["scale"]}, rebate,',
                  f'  {o["outside"]}, {o["tri"]}, {o["odd"]}, {o["miss"]}⟩',
                  f"end Region{j}", ""]
    return "\n".join(lines + [f"end {NAMESPACE}", ""])


def replay(certificate, groups, check, outputs):
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description="Verify the integer arithmetic and Lean data.")
    parser.add_argument("--write", action="store_true", help="Regenerate Lean data")
    args = parser.parse_args()
    data = (ROOT / certificate).read_bytes()
    print(certificate, sha256(data).hexdigest())
    certs = json.loads(data)
    covered = set()
    for o in certs:
        counts, slots = check(o)
        assert not covered.intersection(slots)
        covered.update(slots)
        print(o["group"], o["xlo"], o["xhi"], counts, o["population"])
    assert covered == {(g, x) for g in groups for x in range(26)}
    for name, render in outputs.items():
        path = ROOT / name
        expected = render(certs)
        if args.write:
            path.write_text(expected, encoding="utf-8", newline="\n")
        assert path.read_text(encoding="utf-8") == expected, name
    print(f"Verified {len(certs)} offers covering {len(covered)} cases.")


if __name__ == "__main__":
    replay("Order67G11TwentyFiveCertificate.json", REQUIREMENTS, verify, {
        "Order67G11TwentyFiveRequirements.lean": lambda _: requirements_text(),
        "Order67G11TwentyFiveData.lean": data_text,
    })
