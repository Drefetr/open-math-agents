"""Verify and render the eighteen-high predecessor table by exact integer replay."""
import argparse
import json
from pathlib import Path
from hashlib import sha256

from Order67G11SeventeenTables import (
    WEIGHT, colourable, noncolourable, triangle_rows, render,
)

def check(rows, cap, tri, done):
    excluded = {8: 35, 9: 42, 10: 48, 11: 55}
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


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = Path(__file__).with_suffix(".json").read_bytes()
    print("Certificate SHA-256", sha256(data).hexdigest())
    obj = json.loads(data)
    assert obj["weights"] == list(WEIGHT.values())
    assert obj["orders"] == {"8":34, "9":41, "10":47, "11":54, "12":60}
    tri = triangle_rows()
    assert len(tri[3]) == 9
    check(obj["rows"], 18, tri, {})
    out = ["""import Order67G11Check

/-! Order-67 child prices for eighteen highs.
Regenerate with python Order67G11EighteenTables.py --write. -/
namespace Erdos151.Order67.G11.Eighteen
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def empty : Table := ⟨0, 0, [], false⟩
"""]
    prev = "empty"
    for s in range(8,13):
        prev = render(out, obj["rows"], 18, s, prev)
    assert [r["n"] for r in obj["rows"] if r["s"]==12] == list(range(53,61))
    out.append("end Erdos151.Order67.G11.Eighteen\n")
    text = "\n".join(out)
    path = Path(__file__).with_name("Order67G11EighteenTablesData.lean")
    if args.write:
        path.write_text(text, encoding="utf-8", newline="\n")
    assert path.read_text("utf-8-sig") == text
    print("Verified", path.name)


if __name__ == "__main__":
    main()
