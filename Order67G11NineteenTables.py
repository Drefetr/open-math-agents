"""Exact integer replay of the lifted predecessor tables for nineteen highs.

Use --write to regenerate the Lean arithmetic module from the JSON rows.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11SeventeenTables import WEIGHT, colourable, noncolourable, render
from Order67G11TriangleLift import lifted_rows

CAPS = (19, 18, 17, 16, 15, 14, 12)
FIRST = {8: 14, 9: 23, 10: 30, 11: 40, 12: 53}
EXCLUDED = {8: 35, 9: 42, 10: 48, 11: 55}


def verify(data, caps=CAPS, active=15):
    assert WEIGHT == {8: 50, 9: 46, 10: 43, 11: 40, 12: 33}
    keys = [(max(caps), s) for s in range(8, 12)] + [(k, 12) for k in caps]
    assert set(data) == {f"{k}_{s}" for k, s in keys}
    tri = lifted_rows()
    done = {}
    for cap, s in keys:
        rows = data[f"{cap}_{s}"]
        assert [row["n"] for row in rows] == list(range(FIRST[s], EXCLUDED.get(s, 60) + 1))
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
            assert (target is None) == (n == EXCLUDED.get(s))
            colourable(s, n, target, tri[s], WEIGHT[s], cap)
            trials, impossible = noncolourable(row, done, cap, EXCLUDED, active)
            count += trials
            skipped += impossible
            if s != 12:
                assert (s, n) not in done
                done[s, n] = target
        print(f"H <= {cap}, s = {s}, {len(rows)} rows, {count} scores, "
              f"{skipped} profiles excluded by the previous order bound")


def lean_data(data):
    out = ["""import Order67G11LiftRowsCheck

/-! Lifted child prices for the nineteen-high endpoint.
Regenerate with python Order67G11NineteenTables.py --write. -/
namespace Erdos151.Order67.G11.Nineteen
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def empty : Table := ⟨0, 0, [], false⟩
"""]
    prev = "empty"
    for s in range(8, 12):
        prev = render(out, data[f"19_{s}"], 19, s, prev)
    for cap in CAPS:
        render(out, data[f"{cap}_12"], cap, 12, prev)
    out.append("end Erdos151.Order67.G11.Nineteen\n")
    return "\n".join(out).replace(" : checkTable ", " : lifted_checkTable ")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    raw = Path(__file__).with_suffix(".json").read_bytes()
    print("Certificate SHA-256", sha256(raw).hexdigest())
    data = json.loads(raw)
    verify(data)
    text = lean_data(data)
    output = Path(__file__).with_name("Order67G11NineteenTablesData.lean")
    if args.write:
        output.write_text(text, encoding="utf-8", newline="\n")
    assert output.read_text("utf-8-sig") == text
    print("Matched", output.name)


if __name__ == "__main__":
    main()
