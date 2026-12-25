"""Generate the exact order-85 26-high certificates for kernel checking."""
from pathlib import Path
import argparse

from GeneralComparisonProbe import ORDER85_HIGH27, SEEDS, allowance
from GenerateOrder85Certificates import dispatch, table


def prices():
    for k, floor, baseline, main, inactive, *_ in ORDER85_HIGH27:
        if 23 <= k <= 26:
            main = (-1, 445 - 10*k)
        yield k, floor, baseline, main, inactive
    yield 32, 132, (2, 121), (0, 129), (13, 44)


def cases(count):
    return (" ∨ ".join(f"i = {p}" for p in range(count)),
            " | ".join(["rfl"] * count))


OPTIONS = ["set_option maxRecDepth 40000 in", "set_option maxHeartbeats 3000000 in"]


def emit_potential(k, weight, loss, row_builder=table):
    rows = row_builder(k, weight, loss)
    packed = []
    for row in rows:
        assert min(row) >= 0 and max(row) < 65536
        packed.append(f"({len(row)}, {sum(x << (16*i) for i, x in enumerate(row))})")
    text = ["private def values : Nat → Prod Nat Nat",
            *[f"  | {j} => {entry}" for j, entry in enumerate(packed)], "  | _ => (0, 0)", ""]
    for j, row in enumerate(rows):
        blocks = (len(row)+15)//16
        disjunction, patterns = cases(blocks)
        text += OPTIONS + [f"private theorem row{j} : verifyRow values {k} {weight} {loss} {j} = true := by",
                           f"  apply verifyRow_of_slices (b := {blocks}) rfl (by decide)",
                           "  intro i hi",
                           f"  rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel", ""]
    text += [f"def potential : Potential {k} {weight} {loss} where",
             "  rows := values", "  checked := by", "    intro j hj"]
    branches = dispatch(0, k, "    ")
    for pos in range(len(branches)-2, -1, -1):
        if branches[pos].endswith("· "):
            branches[pos] += branches.pop(pos+1).lstrip()
    return text + branches + [""]


def module(k, floor, baseline, main, inactive):
    a, u = main
    t, v = inactive
    weight, loss = 84-k-2*a, 4*(t-a)
    fresh = 23 <= k <= 26 or k == 32
    text = ["import Order85High26Numerics"]
    if not fresh:
        text += [f"import Order85Numerics.Depth{k}"]
    args = [floor, a, u, t, v, *baseline]
    text += ["", f"namespace Order85Numerics.High26.Depth{k}", "",
             f"def prices : Prices := ⟨{', '.join(map(str, args))}⟩", ""]
    if fresh:
        text += emit_potential(k, weight, loss)
    else:
        text += [f"def potential : Potential {k} {weight} {loss} :=",
                 f"  ⟨Order85Numerics.Depth{k}.certificate.rows, Order85Numerics.Depth{k}.certificate.checked⟩", ""]
    blocks = (277-(18+8*k)+4)//4
    disjunction, patterns = cases(blocks)
    text += [f"def certificate : Certificate {k} prices where", "  potential := potential",
             "  margins := by", f"    apply margins_of_slices (b := {blocks}) (by decide)",
             "    intro i hi",
             f"    rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel", "",
             f"end Order85Numerics.High26.Depth{k}", ""]
    return '\n'.join(text)


def replay():
    for k, floor, baseline, main, inactive in prices():
        m = 84-k
        a, u = main
        t, v = inactive
        weight, loss = m-2*a, 4*(t-a)
        assert 0 <= loss <= weight
        assert all(s*d+b <= d*d+SEEDS[13][m-d-1]
                   for s, b in [baseline, main, inactive] for d in range(15))
        assert (m-2*baseline[0])*(floor-1) < m*baseline[1]
        root = table(k, weight, loss)[k]
        margins = []
        for d in range(18+8*k, 278):
            y = (4988-18*d)//28
            for b in range(18+8*k, d+1):
                g, z = d-b, b-(18+8*k)
                upper = 1700+2*y-d
                p = 40*(k+1)-2*z-2*allowance(14, 27, k, g)
                if 4*floor+p <= upper:
                    margin = 4*(m*u+(v-u)*26)+loss*(260+y)+root[g]-(2*weight-loss)*z-weight*upper
                    margins.append((margin, d, b))
        assert [(d,b) for margin,d,b in margins if margin <= 0] == ([(218,218)] if k == 25 else [])
        print(k, len(margins), min(margins)[0])
    assert table(25, 12, 11)[25][0] == 8486
    assert table(25, 61, 52)[25][0] == 43192
    candidates = []
    for p in range(710, 783):
        max_edges = (1558-p)//4
        minimum_loss = (12961-61*max_edges+12)//13
        maximum_loss = (61*p-43192)//52
        candidates.extend((p, j) for j in range(minimum_loss, maximum_loss+1))
    assert candidates == [(726, 21), (778, 82)]
    assert all(12*p-11*j < 8486 for p, j in candidates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    replay()
    folder = Path(__file__).resolve().parent / "Order85High26Numerics"
    folder.mkdir(exist_ok=True)
    files = {f"Depth{k}.lean": module(k, *data) for k, *data in prices()}
    files["Certificates.lean"] = "".join(f"import Order85High26Numerics.Depth{k}\n" for k, *_ in prices())
    files["Extra25.lean"] = "\n".join(["import Order85High26Numerics", "",
        "namespace Order85Numerics.High26.Extra25", "", *emit_potential(25, 12, 11),
        "end Order85Numerics.High26.Extra25", ""])
    for name, text in files.items():
        if args.check:
            assert (folder / name).read_text(encoding="utf8") == text, name
        else:
            (folder / name).write_text(text, encoding="utf8")


if __name__ == "__main__":
    main()
