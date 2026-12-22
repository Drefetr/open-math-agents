"""Exact integer replay of the lifted predecessor tables for twenty highs.

Use --write to regenerate the Lean arithmetic module from the JSON rows.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11SeventeenTables import render
from Order67G11NineteenTables import verify

CAPS = (20, 19, 18, 17, 16, 15, 14, 13, 12)
ACTIVE = 20


def lean_data(data):
    out = ["""import Order67G11LargeCheck

/-! Weighted child prices with at least twenty active vertices in each
critical marked graph for the twenty-high endpoint.
Regenerate with python Order67G11TwentyTables.py --write. -/
namespace Erdos151.Order67.G11.Twenty
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def empty : Table := ⟨0, 0, [], false⟩
"""]
    prev = "empty"
    for s in range(8, 12):
        prev = render(out, data[f"20_{s}"], 20, s, prev)
    for cap in CAPS:
        render(out, data[f"{cap}_12"], cap, 12, prev)
    out.append("end Erdos151.Order67.G11.Twenty\n")
    return "\n".join(out).replace(" : checkTable ", f" : large_checkTable {ACTIVE} ")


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
    output = Path(__file__).with_name("Order67G11TwentyTablesData.lean")
    if args.write:
        output.write_text(text, encoding="utf-8", newline="\n")
    assert output.read_text("utf-8-sig") == text
    print("Matched", output.name)


if __name__ == "__main__":
    main()
