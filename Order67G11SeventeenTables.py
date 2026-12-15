"""Replay all seventeen-high predecessor coefficients using only integer arithmetic.

Run without flags to verify both the JSON and the generated Lean data.
Pass --write to regenerate Order67G11SeventeenTablesData.lean.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11Verify import colourable, natural, profiles, triangle_rows

HERE = Path(__file__).resolve().parent
WEIGHT = {8: 50, 9: 46, 10: 43, 11: 40, 12: 33}


def noncolourable(row, done, cap, excluded, active=15):
    s, n, j = row["s"], row["n"], row["j"]
    # A noncolourable core has some marked degree at least nine.
    if s == 8:
        return 0, 0
    scale, base, Y = row["scale"], row["base"], row["Y"]
    H, core, C = row["H"], row["core"], row["C"]
    assert row["core9"] == row["totalH"] == 0
    assert min(scale, H, core, C) >= 0 and len(row["U"]) <= 1
    u, a = row["U"][0] if row["U"] else (WEIGHT[s-1], 0)
    assert u == WEIGHT[s-1] and a >= 0
    cases = skipped = 0
    for d, b, k, delta, _, charge in profiles(s, n):
        h = d - b
        if h >= 9 and k <= 3:
            continue
        q = natural(n - 1 - d) + k
        if q >= excluded[s-1]:
            assert done[s-1, excluded[s-1]] is None
            skipped += 1
            continue
        # A zero deletion coefficient does not consume a predecessor.
        f = done[s-1, q] if a else 0
        assert f is not None
        t = h-k
        w = natural(k*t - k*delta)//2
        for y in range(h + 1):
            deletion = (n - 2*d + 2*y)*(100*d - u*h) - 2*f + 2*(100-u)*(w-k)
            rhs = base - H*(b >= 6) + core*(h >= 8) + C*charge + Y*(k-y) + a*deletion
            assert scale*(100*d - j*h) >= rhs, (s, n, d, b, k, y)
            cases += 1
    total = n*base - cap*H + active*core
    if scale == 0:
        assert total > 0, (s, n, "no contradiction")
    else:
        assert row["floor"] is not None and total > 2*scale*(row["floor"] - 1), (s, n)
    return cases, skipped


def source(k):
    if k == 17:
        return []
    name = "Fifteen" if k == 15 else "Sixteen"
    obj = json.loads((HERE / f"Order67G11{name}Certificate.json").read_text("utf-8-sig"))
    return [r for r in obj['rows'] if r['s'] <= 10]


def check(rows, cap, tri, done):
    excluded = {8: 35, 9: 42 if cap == 17 else 41, 10: 48, 11: 55}
    total = 0
    for row in rows:
        s, n, f = row["s"], row["n"], row["floor"]
        assert (s,n) not in done and row["j"] == WEIGHT[s]
        assert all(type(v) is int for k,v in row.items() if k not in {"floor", "U"})
        assert all(len(pair) == 2 and all(type(v) is int for v in pair)
                   for pair in row.get("U", []))
        assert f is None or (type(f) is int and f >= 0)
        assert (f is None) == (n == excluded.get(s))
        colourable(s, n, f, tri[s], WEIGHT[s], cap)
        cases, _ = noncolourable(row, done, cap, excluded)
        total += cases
        done[s,n] = f
    for s, n in excluded.items():
        assert done[s,n] is None
    print(f"H <= {cap}, {len(rows)} rows, {total} local comparisons")


def render(out, rows, cap, s, prev):
    part = [r for r in rows if r["s"] == s]
    first = part[0]["n"]
    assert [r["n"] for r in part] == list(range(first, first+len(part)))
    values = [r["floor"] for r in part if r["floor"] is not None]
    closed = "true" if s < 12 else "false"
    name = str(cap) if s == 12 else f"{cap}_{s}"
    table = f"table{name}"
    duals = []
    for row in part:
        if s == 8:
            continue
        data = [row[k] for k in ("scale","base","H","core","C","Y")]
        data.append(row["U"][0][1] if row["U"] else 0)
        duals.append("⟨" + ", ".join(map(str,data)) + "⟩")
    seq = "\n  " + ",\n  ".join(duals) if duals else ""
    out.append(f"""def {table} : Table := ⟨{WEIGHT[s]}, {first},
  {values}, {closed}⟩

def duals{name} : List Dual := [{seq}]

theorem checked{name} : checkTable {prev} {table} {cap} 13 {s} duals{name} = true := by
  decide +kernel
#print axioms checked{name}
""")
    return table


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = Path(__file__).with_suffix(".json").read_bytes()
    print("Certificate SHA-256", sha256(data).hexdigest())
    obj = json.loads(data)
    tri = triangle_rows()
    assert len(tri[3]) == 9
    out = ["""import Order67G11FifteenData
import Order67G11SixteenData

/-! Integer predecessor certificates for the seventeen-high endpoint.
Regenerate with python Order67G11SeventeenTables.py --write. -/
namespace Erdos151.Order67.G11.Seventeen
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def empty : Table := ⟨0, 0, [], false⟩
"""]
    for cap in (17,16,15):
        part = obj[str(cap)]
        assert part["weights"] == list(WEIGHT.values())
        assert part["orders"] == {"8":34,"9":41 if cap==17 else 40,"10":47,"11":54,
                                  "12":60 if cap==17 else 59}
        rows = part["rows"]
        done = {}
        check(source(cap) + rows, cap, tri, done)
        if cap == 15:
            pred15 = {key:value for key,value in done.items() if key[0] <= 11}
        prev = {15:"Fifteen.table10",16:"Sixteen.table10",17:"empty"}[cap]
        for s in range(8 if cap==17 else 11, 13):
            prev = render(out, rows, cap, s, prev)
        assert [r["n"] for r in rows if r["s"]==12] == list(range(53,61 if cap==17 else 60))
    check(obj["rows14"], 14, tri, pred15)
    assert [r["n"] for r in obj["rows14"]] == list(range(53,60))
    render(out, obj["rows14"], 14, 12, "table15_11")
    out.append("end Erdos151.Order67.G11.Seventeen\n")
    text = "\n".join(out)
    path = HERE / "Order67G11SeventeenTablesData.lean"
    if args.write:
        path.write_text(text, encoding="utf-8")
    assert path.read_text("utf-8-sig") == text
    print("Verified", path.name)


if __name__ == "__main__":
    main()
