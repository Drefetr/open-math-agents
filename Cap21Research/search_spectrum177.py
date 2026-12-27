"""Exact branchwise spectra at (94, 35, -20).

Recover compatible endpoint profiles from Lean, mix their attached rows
with integer weights, and check every resulting profile. The full host
upper certificates are replayed separately by search_maximum177.py.
"""
import csv
import io
from pathlib import Path
import re

from live177 import archived
from search_bare177 import crossing
from search_eight177 import (FLAGS, ROOTS, SOURCE, light, mass, minimum,
                             read_blocks, support, validate)
from search_maximum177 import records
from search_positive177 import DRY

TABLE = Path(__file__).with_name("spectrum177.csv")


def replacement(k, index, code, pair, h, a):
    module = f"SpectrumZero{index//3+1:02d}"
    key = f"Zero{k}_177"
    src = (SOURCE/f"{module}.lean").read_text()
    flags = ",".join("true" if c == "1" else "false" for c in code)
    decl = f"theorem zero{k} : Fixed ⟨{pair[0]},{pair[1]}⟩ ⟨{flags}⟩ {h} {a} 0 := by"
    proof = src.split(decl)[1].split("#print", 1)[0]
    assert f"(L:={key}Hosts) (U:={key}Entries)" in proof
    den = int(re.search(r"\(D:=(\d+)\)", proof).group(1))
    return den, archived(module, key), f"zero{k}"


def endpoints():
    old = {}
    for idx, (code, h, pairs, den, rows) in enumerate(read_blocks(), 1):
        for pair in pairs:
            assert h == minimum(code, pair)
            old.setdefault((code, pair), (h, 38-h, (den, rows, f"eightBlock{idx:02d}_data")))
    fresh = 0
    found = {}
    for k, (code, pair, top, h, a, den, rows) in enumerate(records(), 1):
        key = code, pair
        assert key not in found and top > 0
        old_h, old_a, zero = old[key]
        if (h, a) != (old_h, old_a):
            zero = replacement(k, fresh, code, pair, h, a)
            fresh += 1
        found[key] = top, h, a, zero, (den, rows, f"fixed{k}")
    assert len(old) == 122 and len(found) == 119 and fresh == 26
    assert old.keys() - found.keys() == DRY
    for key in DRY:
        h, a, zero = old[key]
        found[key] = 0, h, a, zero, zero
    return found


def scaled(rows, factor):
    assert factor >= 0
    return [(n*factor, role, data, tag) for n, role, data, tag in rows] if factor else []


def check_table(found):
    """The human-readable layer grid uses a dash for an excluded branch."""
    text = TABLE.with_name("Refinements.md").read_text()
    header = "| Light | Broad | 00 | 01 | 10 | 11 |"
    lines = text.split("## Maximum integral bare crossings at 177")[1].split(header)[1]
    grid = {}
    for line in lines.split("\n\n", 1)[0].splitlines()[2:]:
        i, j, *values = (cell.strip() for cell in line.strip("|").split("|"))
        for code, value in zip(FLAGS, values, strict=True):
            if value != "—":
                key = code, (int(i), int(j))
                assert key not in grid
                grid[key] = int(value)
    assert grid == {key: record[0] for key, record in found.items()}


def replay():
    """All X use the same H, A, first host and denominator within a branch."""
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers",
                     "min_X", "max_X", "count", "witness_H", "witness_A",
                     "common_denominator", "zero_proof", "maximum_proof"])
    totals = dict.fromkeys(FLAGS, 0)
    found = endpoints()
    check_table(found)
    for (code, pair), (top, h, a, zero, high) in sorted(found.items()):
        d, left, low_proof = zero
        e, right, high_proof = high
        den = d*e*top if top else d
        assert den > 0
        writer.writerow([*code, *pair, 0, top, top+1, h, a, den, low_proof, high_proof])
        for x in range(top+1):
            rows = scaled(left, e*(top-x)) + scaled(right, d*x) if top else left
            assert all(n > 0 for n, *_ in rows)
            assert crossing(rows) == x*den
            assert mass(rows)[ROOTS[code[1]]] >= den
            assert (support(rows)[0], light(rows)) == (h*den, a*den)
            validate(rows, den, pair, code, True)
            totals[code] += 1
    assert list(totals.values()) == [238, 249, 862, 922] and sum(totals.values()) == 2271
    return out.getvalue()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert replay() == TABLE.read_text()
    print("177 integral X spectra, 122 intervals, 26 new zero assignments, "
          "2,271 branch/count pairs replayed without gaps")
