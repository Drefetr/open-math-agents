"""Render and replay the colourable exclusion for exactly twenty-one highs."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from Order67G11NineteenColour import check_deficiency, render
from Order67G11TriangleLift import lifted_rows


def verify(obj):
    counts, maxima = check_deficiency(obj, lifted_rows()[12], 21)
    gap = 46*maxima[0] + 21*maxima[1]
    assert sum(counts) == 958
    assert gap == obj["population"] == -156729
    print(f"n=67 H=21, counts {counts}, maxima {maxima}, gap {gap}")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate Lean literals")
    args = parser.parse_args()
    cert = Path(__file__).with_suffix(".json")
    data = cert.read_bytes()
    print(cert.name, sha256(data).hexdigest())
    obj = json.loads(data)
    body = render(obj, 'TwentyOne')
    verify(obj)
    path = cert.with_name("Order67G11TwentyOneColourData.lean")
    if args.write:
        path.write_text(body, encoding="utf8", newline="\n")
    assert path.read_text(encoding="utf8") == body
    print("Matched", path.name)


if __name__ == "__main__":
    main()
