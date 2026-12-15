"""Check the new cap-22 rows. The smaller caps reuse the preceding proof."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11SeventeenTables import render
from Order67G11TwentyOneTables import verify, EXCLUDED


def lean_data(data):
    out = ["""import Order67G11TwentyOneTablesData

/-! Weighted prices for inherited high count at most 22. The smaller
caps continue to use the preceding tables. Regenerate with
python Order67G11TwentyTwoTables.py --write. -/
namespace Erdos151.Order67.G11.TwentyTwo
open TwentyOne (poolCheckTable empty)
set_option maxRecDepth 180000
set_option maxHeartbeats 0
"""]
    prev = "empty"
    for s in range(8, 13):
        prev = render(out, data[f"22_{s}"], 22, s, prev)
    out.append("end Erdos151.Order67.G11.TwentyTwo\n")
    return "\n".join(out).replace(" : checkTable ", " : poolCheckTable 21 ")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    raw = Path(__file__).with_suffix(".json").read_bytes()
    print("Certificate SHA-256", sha256(raw).hexdigest())
    data = json.loads(raw)
    verify(data, (22,), 21, {**EXCLUDED, 10: 49})
    text = lean_data(data)
    output = Path(__file__).with_name("Order67G11TwentyTwoTablesData.lean")
    if args.write:
        output.write_text(text, encoding="utf-8", newline="\n")
    assert output.read_text("utf-8-sig") == text
    print("Matched", output.name)


if __name__ == "__main__":
    main()
