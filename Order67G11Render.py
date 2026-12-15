"""Render a consecutive fixed-weight G11 certificate as kernel-checked Lean data."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def render(obj, high=14):
    text = """import Order67G11Check

/-! Fixed-weight certificates. All comparisons reduce in the Lean kernel.
Regenerate with python Order67G11Render.py. -/

namespace Erdos151.Order67.G11
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def initial : Table := ⟨0, 0, [], false⟩
"""
    namespace = "Erdos151.Order67.G11"
    if high == 15:
        text = text.replace(namespace, namespace + ".Fifteen")
        namespace += ".Fifteen"
    prev = "initial"
    for tag in ((8, 9, 10, 11, 12, 31) if high == 14 else range(8, 13)):
        s = min(tag, 12)
        rows = obj["rows31"] if tag == 31 else [r for r in obj["rows"] if r["s"] == s]
        if s == 12:
            prev = "table11"
        first = rows[0]["n"]
        assert [r["n"] for r in rows] == list(range(first, first+len(rows)))
        j = 31 if tag == 31 else obj["weights"][s-8]
        assert all(r["j"] == j for r in rows)
        closed = rows[-1]["floor"] is None
        vals = [r["floor"] for r in rows if r["floor"] is not None]
        assert len(vals) + int(closed) == len(rows)
        assert first+len(vals)-1 == obj["orders"][str(s)]
        text += f"\ndef table{tag} : Table := ⟨{j}, {first},\n  {vals}, {str(closed).lower()}⟩\n"
        duals = []
        for r in rows:
            if s == 8:
                continue
            assert not r["core9"] and not r["totalH"] and len(r["U"]) <= 1
            u, a = r["U"][0] if r["U"] else (obj["weights"][s-9], 0)
            assert u == obj["weights"][s-9]
            coeffs = [r[key] for key in ("scale", "base", "H", "core", "C", "Y")] + [a]
            duals.append("  ⟨" + ", ".join(map(str, coeffs)) + "⟩")
        text += f"\ndef duals{tag} : List Dual := [" + ("\n" if duals else "") + ",\n".join(duals) + "]\n"
        text += f"""
theorem checked{tag} : checkTable {prev} table{tag} {high} 13 {s} duals{tag} = true := by
  decide +kernel
#print axioms checked{tag}
"""
        prev = f"table{tag}"
    return text + f"\nend {namespace}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare the generated tables without writing them")
    args = parser.parse_args()
    for high, suffix in ((14, ""), (15, "Fifteen")):
        base = f"Order67G11{suffix}"
        data = json.loads((ROOT / (base + "Certificate.json")).read_bytes())
        target = ROOT / (base + "Data.lean")
        content = render(data, high)
        if args.check:
            if target.read_text(encoding="utf-8") != content:
                raise SystemExit(f"{target.name} differs from {base}Certificate.json")
            print(f"{target.name} matches {base}Certificate.json")
        else:
            target.write_text(content, encoding="utf-8", newline="\n")
