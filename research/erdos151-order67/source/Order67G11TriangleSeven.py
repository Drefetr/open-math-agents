"""Propagate the order-26 and order-27 gains using scalar witnesses for ranks 9 through 13.

The proofs are in Order67G11TriangleSevenAverage and Order67G11TriangleSevenShort.
Use --write to regenerate the witness lists checked in Lean.
"""
import argparse
from pathlib import Path

from Order67G11TriangleLift import lifted_rows

DATA = Path(__file__).with_name("Order67G11TriangleSevenData.lean")


def _generate():
    old = lifted_rows()
    out = {s: old[s][:] for s in range(9)}
    assert out[8][27] == 58
    assert out[8][26] == 51
    out[8][26] = 52
    out[8][27] = 59
    rows = {}
    for s in range(9, 14):
        prev, row, rows[s] = out[s - 1], [0], []
        for n in range(1, len(prev) + s + 2):
            pairs = [(d, d*d + prev[n - 1 - d])
                     for d in range(min(s, n - 1) + 1) if n - 1 - d < len(prev)]
            if not pairs:
                rows[s].append("⟨none,0,0⟩")
                break
            choices = []
            for a in range((n + 1) // 2):
                c = min(e - a*d for d, e in pairs)
                if c >= 0:
                    choices.append(((n*c + n - 2*a - 1) // (n - 2*a), -a, c))
            f, neg, c = max(choices)
            rows[s].append(f"⟨some {f},{-neg},{c}⟩")
            if 2*f > s*n:
                break
            row.append(f)
        assert len(rows[s]) == len(row)
        assert all(a >= b for a, b in zip(row, old[s]))
        out[s] = row
    return out, rows


def seven_rows() -> dict[int, list[int]]:
    """Lower bounds indexed by independence cap and order."""
    return _generate()[0]


def _render(rows):
    src = """import Order67G11TriangleLiftData

/-! Scalar degree witnesses propagating the order-26 and order-27 improvements. -/
namespace Erdos151.Order67.G11.TriangleSeven
open TriangleFloor
open Scalar (rowFloors)
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def sevenFloors8 := (lifted8.set 26 52).set 27 59
"""
    for s in range(9, 14):
        src += f"\ndef rows{s} : List Scalar.Row := [\n  " + ",\n  ".join(rows[s]) + "]\n"
        src += f"def sevenFloors{s} := rowFloors rows{s}\n"
        src += (f"theorem checked{s} : rankValid {s} sevenFloors{s-1} rows{s} = true "
                ":= by decide +kernel\n")
    src += "\ndef sevenRow : Nat → List Nat\n"
    src += "".join(f"  | {s} => sevenFloors{s}\n" for s in range(8, 14))
    return src + """  | s => liftedTriangleRow s

#print axioms checked13
end Erdos151.Order67.G11.TriangleSeven
"""


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    out, rows = _generate()
    text = _render(rows)
    if parser.parse_args().write:
        DATA.write_text(text, encoding="utf-8")
    assert DATA.read_text(encoding="utf-8-sig") == text
    print("T12(53..60)", out[12][53:61], "T13(67)", out[13][67])
