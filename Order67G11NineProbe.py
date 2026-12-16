"""Recheck the fixed Seven population margins at eight and nine heavies.

This deliberately doesn't render or change any existing certificates. Run
SevenVerify first to verify the corresponding local maxima/Lean sources.
"""
import argparse
import hashlib
import json
from pathlib import Path

PIN = "0a207f8741e5cee6d533ab91b9fccec66c0ad18f4ebbbe52fc72ad6c08685d3b"
CUT126 = {0: None, 4: 35, 6: 29}
CUT128 = {0: None, 5: 24, 6: 20}
COVER = {
    8: {"Small7": 26, "M0": 30, "N0": 24, "L0": 0, "E0": 0, "COL0": None},
    9: {"Small7": 31, "M0": 32, "N0": 24, "L0": 29, "E0": 0, "COL0": None},
}


def best(offers, x, z):
    return min(
        (
            41 * o["low"] + 26 * o["high"] + 4 * o["mu"] * x * (x - 1)
            - x * o["theta"] - 21 * o["core"] - 8 * o["outside"]
            - o["required"] - z * o["zRate"]
            for o in offers
            if z >= o["zFloor"]
            and (not o["cut126"] or z < CUT126[o["cut126"]])
            and (not o["cut128"] or z < CUT128[o["cut128"]])
        ),
        default=None,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seven_json", type=Path)
    args = parser.parse_args()
    data = args.seven_json.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != PIN:
        raise SystemExit(f"Unexpected Seven certificate SHA-256: {digest}")
    offers = json.loads(data)
    for x, expected in COVER.items():
        for group, threshold in expected.items():
            rows = [o for o in offers if o["group"] == group]
            if not rows or any(o["zRate"] < 0 or o["zFloor"] > 35 for o in rows):
                raise SystemExit(f"Unsupported offer: {group}")
            # All applicability guards are stable at Z>=35; scores there
            # are nonincreasing. An uncovered row at Z=35 is not a claim
            # about larger Z unless its unbounded offers have zero Z-price.
            for z in range(36):
                score = best(rows, x, z)
                covered = score is not None and score < 0
                if covered != (threshold is not None and z >= threshold):
                    raise SystemExit(f"Unexpected margin at {(x, group, z)}: {score}")
            if threshold is None and any(o["zRate"] for o in rows
                                         if not o["cut126"] and not o["cut128"]):
                raise SystemExit(f"Coverage might change above Z=35: {group}")
            print(x, group, "no coverage" if threshold is None else f"Z >= {threshold}")


if __name__ == "__main__":
    main()
