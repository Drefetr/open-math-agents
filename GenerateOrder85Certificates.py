"""Regenerate the literal Order85Numerics gap tables.

The emitted proofs check each row against its predecessor. Python only
chooses the candidate entries and does not supply evidence to Lean.
"""

from pathlib import Path
import argparse

from GeneralComparisonProbe import ORDER85_HIGH27


def table(k, weight, loss):
    rows = []
    for j in range(k + 1):
        limit = 277 - (18 + 8*k) + 14*(k-j)
        rows.append([
            weight*(28-2*min(6, gap//27)) if j == 0 else
            min(weight*(40-4*s)-loss*b+rows[j-1][gap+14-2*s-b]
                for s in range(min(6, gap//(27+j))+1)
                for b in range(7-s))
            for gap in range(limit+1)
        ])
    return rows


def dispatch(lower, upper, indent):
    if lower == upper:
        return [f"{indent}have eq : j = {lower} := by omega",
                f"{indent}rw [eq]", f"{indent}exact row{lower}"]
    mid = (lower + upper) // 2
    return ([f"{indent}by_cases h : j <= {mid}",
             f"{indent}\u00b7 "] + dispatch(lower, mid, indent+"  ") +
            [f"{indent}\u00b7 "] + dispatch(mid+1, upper, indent+"  "))


def module(k, floor, a, u, t, v):
    rows = table(k, 84-k-2*a, 4*(t-a))
    packed = []
    for row in rows:
        assert max(row) < 65536
        packed.append(f"({len(row)}, {sum(x << (16*i) for i, x in enumerate(row))})")
    text = ["import Order85Numerics", "", f"namespace Order85Numerics.Depth{k}", "",
            f"def prices : Row := \u27e8{floor}, {a}, {u}, {t}, {v}\u27e9", "",
            "-- Each row stores its length and exact entries in 16-bit slots.",
            "private def values : Nat \u2192 Prod Nat Nat",
            *[f"  | {j} => {entry}" for j, entry in enumerate(packed)], "  | _ => (0, 0)", ""]
    options = ["set_option maxRecDepth 40000 in", "set_option maxHeartbeats 3000000 in"]
    for j, row in enumerate(rows):
        blocks = (len(row)+15)//16
        cases = " \u2228 ".join(f"i = {p}" for p in range(blocks))
        patterns = " | ".join("rfl" for _ in range(blocks))
        text += options + [f"private theorem row{j} : verifyRow values {k} prices {j} = true := by",
                           f"  apply verifyRow_of_slices (b := {blocks}) rfl (by decide)",
                           "  intro i hi",
                           f"  rcases (show {cases} by omega) with {patterns} <;> decide +kernel", ""]
    blocks = (len(rows[-1])+15)//16
    cases = " \u2228 ".join(f"i = {p}" for p in range(blocks))
    patterns = " | ".join("rfl" for _ in range(blocks))
    text += options + [f"private theorem margins : verifyMargins values {k} prices = true := by",
                       f"  apply verifyMargins_of_slices (b := {blocks}) (by decide)",
                       "  intro i hi",
                       f"  rcases (show {cases} by omega) with {patterns} <;> decide +kernel", "",
                       f"def certificate : Certificate {k} prices where",
                       "  rows := values", "  checked := by", "    intro j hj"]
    branches = dispatch(0, k, "    ")
    for pos in range(len(branches)-2, -1, -1):
        if branches[pos].endswith("\u00b7 "):
            branches[pos] += branches.pop(pos+1).lstrip()
    text += branches + ["  margins := margins", "", f"end Order85Numerics.Depth{k}", ""]
    return "\n".join(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the committed literal files")
    args = parser.parse_args()
    output = Path(__file__).resolve().parent / "Order85Numerics"
    files = {"Certificates.lean": "".join(f"import Order85Numerics.Depth{k}\n"
                                         for k, *_ in ORDER85_HIGH27)}
    for k, floor, _, (a, u), (t, v), _, _ in ORDER85_HIGH27:
        files[f"Depth{k}.lean"] = module(k, floor, a, u, t, v)
    if args.check:
        for name, expected in files.items():
            assert (output / name).read_text(encoding="utf-8") == expected, name
        print(f"Verified {len(files)-1} exact literal tables and import list.")
    else:
        output.mkdir(exist_ok=True)
        for name, text in files.items():
            (output / name).write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
