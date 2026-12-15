"""Integer replay of the twenty-two-high prices and all five lower-bound cases.

The graph argument supplies one of the five displayed bounds. For each
one, the corresponding offers cover every possible heavy-vertex count.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11Verify import contacts, natural, profiles
from Order67G11NineteenVerify import check_charges, render_system
from Order67G11DynamicCheck import BOUNDS as REQUIREMENTS

ROOT = Path(__file__).resolve().parent


def render(cert, index):
    ns = f"Erdos151.Order67.G11.TwentyTwo.Region{index}"
    req = "req" + cert['group']
    return f"""import Order67G11TwentyTwoScan

/-! Verified offer for lower bound {cert['group']} with {cert['xlo']} to {cert['xhi']} heavy vertices.
Regenerate with python Order67G11TwentyTwoVerify.py --write. -/
namespace {ns}
open Band
set_option maxRecDepth 180000
set_option maxHeartbeats 0
{render_system(cert)}
def cert : TwentyTwo.Offer := ⟨⟨L, {cert['deletion']}, {cert['balance']}, {cert['theta']},
  {cert['core']}, {cert['low']}, {cert['high']}⟩, {cert['scale']}, {cert['star']}⟩

theorem scan_valid : TwentyTwo.scan cert {req} = true := by decide +kernel
theorem valid : TwentyTwo.Valid cert {req} :=
  ⟨paidPairs, paidMarks, steps, scan_valid, rfl, by decide⟩
#print axioms valid
end {ns}
"""


def check_profile_scores(o, prices):
    rows = check_charges({k: v for k, v in o.items() if k != "group"})
    g, scale = o["group"], o["scale"]
    assert min(o["star"], scale, o["core"]) >= 0 and o["nu"] == 0
    terms = ("weight", "energy", "excess", "mass", "short", "required")
    assert tuple(o[u] for u in terms) == tuple(scale*c for c in REQUIREMENTS[g])
    mu, nu, theta = o["mu"], o["nu"], o["theta"]
    best, count, active = [-10**20, -10**20], 0, 0
    for d, b, k, delta, m, _ in profiles(13, 67):
        q, h, i = 66-d+k, d-b, int(b >= 6)
        if k+3 <= h:
            m = max(m, min((3*h+1)//2, 2*h-5+(h-3-k)**2))
        w = natural(k*(h-k)-k*delta)//2
        ell = contacts(13, 67, d, b)
        for t in range(b+1):
            if (i+t >= 5 and q >= 60) or ell > 2*(4*(b-t)+12*t+11*h):
                continue
            if (b+k >= 11 and b-t >= 7) or (b+k >= 13 and b-t >= 6):
                continue
            cap = min(K for K in prices if K >= 22-i-t)
            floor = prices[cap][min(q,60)-53]
            for f in range(1+int(h >= 8 and h-k >= 4)):
                if f and h == 8 and b == 5 and t <= 2:
                    continue
                j = natural(d-10) if b == 5 else int(not f and 6 <= b < 13 and d == 13)
                a, c, U, V, M, W, extra = rows[f, j, b, t]
                other = t*U+(b-t)*V-a*ell+c*(4*(22-i-t)-ell)+h*M+f*(h-8)*extra
                other += max(r*(W-U)+mu*(2*r*(1-r)-4*r*int(b >= 11)) for r in range(t+1))
                other += theta*int(b >= 11)+f*(o["core"]+nu*(8*(2*b+h-8)+22*(h-8)-ell))
                D = o["P"][f][natural(2*b+h-1-delta)][t]
                R = o["P"][f][natural(2*b+h-1-k)][t]
                cost = h*R if k <= delta else (natural(h*k-2*m)*D+natural(2*m-h*delta)*R)//(k-delta)
                demand = natural(ell//2-4*(b-t)-12*t-3*h-21) if h == k+1 else 0
                other += o["star"]*(h*natural(b-5) - demand)
                bonus = natural(h-3) if k+1 == h else 0
                other += o["weight"]*(d+b-bonus)
                if f:
                    other += o["energy"]*natural(h-7) + o["excess"]*natural(h-8)
                    other += o["mass"]*int(h >= 9) + o["short"]*(5-b)
                for y in range(h+1):
                    deletion = (67-2*d+2*y)*(100*d-33*h)-2*floor+134*(w-k)
                    score = o["deletion"]*deletion+o["balance"]*(k-y)+other+cost
                    best[i] = max(best[i], score)
                    count += 1
                    active += f
    assert best == [o["low"], o["high"]]
    covered = {(g, x) for x in range(o["xlo"], o["xhi"]+1)}
    total = max(45*best[0]+22*best[1]+mu*4*x*(x-1)-theta*x-o["core"]*21-o["required"]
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
    tables = json.loads((ROOT / "Order67G11TwentyTwoTables.json").read_bytes())
    tables.update(json.loads((ROOT / "Order67G11TwentyOneTables.json").read_bytes()))
    prices = {}
    for k in range(13,23):
        group = tables[f"{k}_12"]
        assert [r["n"] for r in group] == list(range(53, 61))
        assert all(r["j"] == 33 and r["s"] == 12 for r in group)
        prices[k] = [r["floor"] for r in group]
    path = ROOT / "Order67G11TwentyTwoCertificate.json"
    print(path.name, sha256(path.read_bytes()).hexdigest())
    certs = json.loads(path.read_bytes())
    assert len(certs) == 14
    seen = set()
    for i, cert in enumerate(certs, 1):
        lean = ROOT / f"Order67G11TwentyTwoRegion{i}.lean"
        text = render(cert, i)
        if opts.write:
            lean.write_text(text, encoding="utf-8", newline="\n")
        assert text == lean.read_text("utf-8-sig")
        print(lean.name)
        cases = check_profile_scores(cert, prices)
        assert cases.isdisjoint(seen)
        seen.update(cases)
    assert seen == {(g, x) for g in REQUIREMENTS for x in range(23)}
    print(f"Verified all {len(seen)} population cases at exactly twenty-two high vertices.")


if __name__ == "__main__":
    main()
