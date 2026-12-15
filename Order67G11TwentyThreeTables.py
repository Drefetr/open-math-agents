"""Exact integer replay of the lifted predecessor tables for twenty-three highs.

Use --write to regenerate the Lean arithmetic module from the JSON rows.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11SeventeenTables import WEIGHT, colourable, noncolourable, render
from Order67G11TriangleSeven import seven_rows

CAPS = (23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13)
ACTIVE = 21
FIRST = {8: 14, 9: 23, 10: 30, 11: 40, 12: 53}
EXCLUDED = {8: 36, 9: 42, 10: 49, 11: 56}


def verify(data, caps=CAPS, active=ACTIVE, excluded=EXCLUDED):
    assert WEIGHT == {8: 50, 9: 46, 10: 43, 11: 40, 12: 33}
    keys = [(max(caps), s) for s in range(8, 12)] + [(k, 12) for k in caps]
    assert set(data) == {f"{k}_{s}" for k, s in keys}
    tri = seven_rows()
    tri[12][57:59] = [240, 252]
    done = {}
    for cap, s in keys:
        rows = data[f"{cap}_{s}"]
        stop = excluded[s] if s < 12 else (63 if cap >= 21 else 62 if cap >= 17 else 61)
        assert [row["n"] for row in rows] == list(range(FIRST[s], stop + 1))
        # Prices below the start are zero by nonnegativity, exactly as in Table.price.
        if s != 12:
            done.update({(s, n): 0 for n in range(FIRST[s])})
        count = skipped = 0
        for row in rows:
            n, target = row["n"], row["floor"]
            assert row["s"] == s and row["j"] == WEIGHT[s]
            assert all(type(v) is int for k, v in row.items() if k not in {"U", "floor"})
            assert all(len(pair) == 2 and all(type(x) is int for x in pair)
                       for pair in row.get("U", []))
            assert target is None or (type(target) is int and target >= 0)
            assert (target is None) == (n == stop)
            colourable(s, n, target, tri[s], WEIGHT[s], cap)
            trials, impossible = noncolourable(row, done, cap, excluded, active)
            count += trials
            skipped += impossible
            if s != 12:
                assert (s, n) not in done
                done[s, n] = target
        print(f"H <= {cap}, s = {s}, {len(rows)} rows, {count} scores, "
              f"{skipped} profiles excluded by the previous order bound")


def lean_data(data):
    out = ["""import Order67G11LargeCheck
import Order67G11TriangleTwelveData

/-! Weighted child prices with at least twenty-one active vertices in each
critical marked graph for the twenty-three-high endpoint.
Regenerate with python Order67G11TwentyThreeTables.py --write. -/
namespace Erdos151.Order67.G11.TwentyThree
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def poolCheckRow (m : Nat) (p : Table) (a : Dual) (H D s n j : Nat) (goal : Option Nat) : Bool :=
  checkColourAt (TriangleTwelve.twelveRow s)[n]? H D s n j goal &&
    (decide (s ≤ 8) || (large_checkTotal m a H n goal && scanDual p a D s n j))

def poolCheckTable (m : Nat) (p T : Table) (H D s : Nat) (duals : List Dual) : Bool :=
  decide (p.j ≤ 100 ∧ T.j ≤ 50 ∧ s ≤ 13 ∧ 0 < T.values.length) &&
    (List.range (T.values.length + (if T.closed then 1 else 0))).all fun i =>
      poolCheckRow m p (duals[i]?.getD default) H D s (T.first+i) T.j T.values[i]?

def empty : Table := ⟨0, 0, [], false⟩
"""]
    prev = "empty"
    for s in range(8, 12):
        prev = render(out, data[f"23_{s}"], 23, s, prev)
    for cap in CAPS:
        render(out, data[f"{cap}_12"], cap, 12, prev)
        # The final null is an actual proved exclusion, including at cap twelve.
        out[-1] = out[-1].replace(", false⟩", ", true⟩")
    out.append("""/-- A stronger exclusion covers all orders at least 60 under cap seventeen. -/
def short (T : Table) : Table := { T with values := T.values.take 7 }

def childTable (b t : Nat) : Table :=
  match t + (if 6 ≤ b then 1 else 0) with
  | 0 => table23
  | 1 => table22
  | 2 => table21
  | 3 => table20
  | 4 => table19
  | 5 => table18
  | 6 => short table17
  | 7 => short table16
  | 8 => short table15
  | 9 => short table14
  | _ => short table13
""")
    out.append("end Erdos151.Order67.G11.TwentyThree\n")
    return "\n".join(out).replace(" : checkTable ", f" : poolCheckTable {ACTIVE} ")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    raw = Path(__file__).with_suffix(".json").read_bytes()
    print("Certificate SHA-256", sha256(raw).hexdigest())
    data = json.loads(raw)
    verify(data, CAPS, ACTIVE)
    text = lean_data(data)
    output = Path(__file__).with_name("Order67G11TwentyThreeTablesData.lean")
    if args.write:
        output.write_text(text, encoding="utf-8", newline="\n")
    assert output.read_text("utf-8-sig") == text
    print("Matched", output.name)


if __name__ == "__main__":
    main()
