"""Generate and replay the selected-slack-five certificates."""
import argparse
from pathlib import Path

from GeneralComparisonProbe import SEEDS, allowance
from GenerateOrder85Certificates import table as table6
from GenerateOrder85High26 import OPTIONS, cases, emit_potential, prices as old_prices


def prices():
    for k, floor, baseline, main, inactive in old_prices():
        yield k, floor, baseline, main, (15, 93) if k == 22 else inactive


def table5(k, weight, loss):
    rows = []
    for j in range(k+1):
        limit = 277-(18+8*k)+14*(k-j)
        rows.append([
            weight*(28-2*min(5, g//27)) if j == 0 else
            min(weight*(40-4*s)-loss*b+rows[j-1][g+14-2*s-b]
                for s in range(min(5, g//(27+j))+1) for b in range(7-s))
            for g in range(limit+1)
        ])
    return rows


def module(k, floor, baseline, main, inactive):
    a, u = main
    t, v = inactive
    weight, loss = 84-k-2*a, 4*(t-a)
    fresh = 22 <= k <= 27
    text = ["import Order85High24Numerics"]
    if not fresh:
        text += [f"import Order85High26Numerics.Depth{k}"]
    args = [floor, a, u, t, v, *baseline]
    text += ["", f"namespace Order85Numerics.High24.Depth{k}", "", "open Order85Numerics.High26 (Prices)", "",
             f"def prices : Prices := ⟨{', '.join(map(str, args))}⟩", ""]
    if fresh:
        text += emit_potential(k, weight, loss, table5)
    else:
        text += [f"def potential : Potential {k} {weight} {loss} :=",
                 f"  Potential.ofSix Order85Numerics.High26.Depth{k}.potential", ""]
    blocks = (277-(18+8*k)+4)//4
    disjunction, patterns = cases(blocks)
    text += OPTIONS + [f"def certificate : Certificate {k} prices where", "  potential := potential",
             "  margins := by", f"    apply margins_of_slices (b := {blocks}) (by decide)",
             "    intro i hi",
             f"    rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel", "",
             f"end Order85Numerics.High24.Depth{k}", ""]
    return '\n'.join(text)


def replay():
    expected = [2376, 1826, 1176, 857, 664, 208, 32, 32, 172,
                264, 308, 498, 884, 1246, 1692, 2178, 2292]
    checked_expected = [2376, 1826, 1176, 857, 664, 138, 32, 32, 172,
                        264, 308, 498, 140, 362, 844, 1192, 1304]
    for k, floor, baseline, (a,u), (t,v) in prices():
        m = 84-k
        weight, loss = m-2*a, 4*(t-a)
        assert 0 <= loss <= weight and 4*(v-u)+10*loss >= 0
        assert all(s*d+b <= d*d+SEEDS[13][m-d-1]
                   for s,b in [baseline,(a,u),(t,v)] for d in range(15))
        assert (m-2*baseline[0])*(floor-1) < m*baseline[1]
        root = table5(k, weight, loss)[k]
        base = 18+8*k
        checked_root = root if 22 <= k <= 27 else table6(k, weight, loss)[k]
        margins = []
        checked_margins = []
        for d in range(base,278):
            y = (4988-18*d)//28
            upper = 1700+2*y-d
            for b in range(base,d+1):
                g, z = d-b, b-base
                if 4*floor+40*(k+1)-2*z-2*allowance(14,27,k,g) <= upper:
                    fixed = 4*(m*u+(v-u)*24)+loss*(240+y)-(2*weight-loss)*z-weight*upper
                    margins.append(fixed+root[g])
                    checked_margins.append(fixed+checked_root[g])
        minimum = min(margins)
        assert minimum == expected[k-16]
        checked_minimum = min(checked_margins)
        assert checked_minimum == checked_expected[k-16]
        print(k, len(margins), minimum, checked_minimum)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    replay()
    folder = Path(__file__).resolve().parent / "Order85High24Numerics"
    folder.mkdir(exist_ok=True)
    files = {f"Depth{k}.lean": module(k, *row) for k, *row in prices()}
    files["Certificates.lean"] = "".join(f"import Order85High24Numerics.Depth{k}\n" for k, *_ in prices())
    for name, text in files.items():
        path = folder / name
        if args.check:
            assert path.read_text(encoding="utf8") == text, name
        elif not path.exists() or path.read_text(encoding="utf8") != text:
            path.write_text(text, encoding="utf8")


if __name__ == "__main__":
    main()
