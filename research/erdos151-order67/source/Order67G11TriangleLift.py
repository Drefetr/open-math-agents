"""Replay the two degree-two improvements and their integer degree recurrence.

Run without arguments to compare with the Lean input or use --write to regenerate.
The graph proof of pair deletion lives in Order67G11TriangleLift.lean.
"""

import argparse
from pathlib import Path

from Order67G11Verify import triangle_rows

DATA = Path(__file__).with_name("Order67G11TriangleLiftData.lean")


def _lift(previous, s, n, target):
    """Check the arithmetic under e < target and return the new floor."""
    assert 2 * (target - 1) < 3 * n
    for d in (0, 1):
        assert previous[s - 1][n - 1 - d] >= target
    assert previous[s - 1][n - 3] >= target - 5
    # Both neighbours of a degree-two vertex have degree two. The union
    # of their closed neighbourhoods removes r <= 5 vertices and >= r edges.
    smaller = previous[s - 2]
    for r in range(6):
        assert n - r >= len(smaller) or smaller[n - r] + r >= target
    return target


def _generate():
    old = triangle_rows()
    out = {s: old[s][:] for s in range(6)}
    out[5][14] = _lift(out, 5, 14, 20)
    rows = {}
    for s in range(6, 14):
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
            row.append(_lift(out, 6, 17, 25) if (s, n) == (6, 17) else f)
        assert len(rows[s]) == len(row)
        out[s] = row
    assert out[12][60] == 276 and out[13][67] == 324
    return out, rows


def lifted_rows() -> dict[int, list[int]]:
    """Certified triangle-free lower bounds indexed by independence cap and order."""
    return _generate()[0]


def _render(rows):
    src = """import Order67G11TriangleValues

/-! Degree witnesses starting with the local improvements at ranks five and six. -/
namespace Erdos151.Order67.G11
open TriangleFloor
open Scalar (Row rowFloors)
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def lifted5 := floors5.set 14 20
"""
    for s in range(6, 14):
        src += f"\ndef liftedRows{s} : List Row := [\n  " + ",\n  ".join(rows[s]) + "]\n"
        rhs = "(rowFloors liftedRows6).set 17 25" if s == 6 else f"rowFloors liftedRows{s}"
        src += f"def lifted{s} := {rhs}\n"
        src += (f"theorem lifted{s}_checked : rankValid {s} lifted{s-1} liftedRows{s} = true "
                ":= by decide +kernel\n")
    src += "\ndef liftedTriangleRow : Nat → List Nat\n"
    src += "".join(f"  | {s} => lifted{s}\n" for s in range(5, 14))
    return src + """  | s => triangleRow s

theorem lifted_lookups : (liftedTriangleRow 12)[60]? = some 276 ∧
    (liftedTriangleRow 13)[67]? = some 324 := by decide +kernel

#print axioms lifted13_checked
#print axioms lifted_lookups
end Erdos151.Order67.G11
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
    print("Checked ranks 5 through 13, including T12(60) = 276 and T13(67) = 324 as floors.")
