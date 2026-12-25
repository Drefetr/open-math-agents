"""Generate and replay the 19-inactive tie-break certificates."""
import argparse
from functools import cache
from pathlib import Path

from GeneralComparisonProbe import SEEDS, allowance
from GenerateOrder85High26 import OPTIONS, cases, emit_potential
from GenerateOrder85High23 import prices as old_prices
from GenerateOrder85High24 import table5


def prices():
    for k, floor, baseline, main, inactive in old_prices():
        if k in (24, 25):
            main = (1, 435-10*k)
        yield k, floor, baseline, main, inactive


@cache
def feasible(k, gap, excess, size):
    return k == 0 or gap >= 27+k or any(
        (e > 5 or 18+8*k+excess <= size*e+(5-e)*gap)
        and feasible(k-1, gap+14-e, excess-e, size-1)
        for e in range(min(6, excess)+1))


def module(k, floor, baseline, main, inactive):
    a, u = main
    t, v = inactive
    weight, loss = 84-k-2*a, 4*(t-a)
    fresh = k not in (22, 23, 26, 27, 28)
    text = ["import Order85High19Numerics"]
    if not fresh:
        source = 23 if k in (23, 28) else 24
        text += [f"import Order85High{source}Numerics.Depth{k}"]
    args = [floor, a, u, t, v, *baseline]
    text += ["", f"namespace Order85Numerics.High19.Depth{k}", "", "open Order85Numerics.High26 (Prices)\nopen Order85Numerics.High24 (Potential)", "",
             f"def prices : Prices := ⟨{', '.join(map(str, args))}⟩", ""]
    if fresh:
        text += [line.replace("verifyRow ", "Order85Numerics.High24.verifyRow ")
                      .replace("verifyRow_of_slices", "Order85Numerics.High24.verifyRow_of_slices")
                 for line in emit_potential(k, weight, loss, table5)]
    else:
        text += [f"def potential : Potential {k} {weight} {loss} :=",
                 f"  Order85Numerics.High{source}.Depth{k}.potential", ""]
    blocks = (277-(18+8*k)+4)//4
    disjunction, patterns = cases(blocks)
    text += OPTIONS + [f"def certificate : Certificate {k} prices where", "  potential := potential",
             "  margins := by", f"    apply margins_of_slices (b := {blocks}) (by decide)",
             "    intro i hi",
             f"    rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel", "",
             f"end Order85Numerics.High19.Depth{k}", ""]
    return '\n'.join(text)


def replay():
    expected = [2444,1948,1160,679,544,41,16,41,14,26,28,229,608,1009,1506,None,None]
    for k, floor, baseline, (a,u), (t,v) in prices():
        m = 84-k
        weight, loss = m-2*a, 4*(t-a)
        assert 0 <= loss <= weight and 4*(v-u)+10*loss >= 0
        assert all(s*d+b <= d*d+SEEDS[13][m-d-1]
                   for s,b in [baseline,(a,u),(t,v)] for d in range(15))
        assert (m-2*baseline[0])*(floor-1) < m*baseline[1]
        root = table5(k, weight, loss)[k]
        base = 18+8*k
        margins = []
        for d in range(base,278):
            y = (4988-18*d)//28
            upper = 1700+2*y-d
            for b in range(base,d+1):
                g, z = d-b, b-base
                if 4*floor+40*(k+1)-2*z-2*allowance(14,27,k,g) > upper:
                    continue
                if feasible(k,g,z,66):
                    margins.append(4*(m*u+(v-u)*19)+loss*(190+y)+root[g]-
                                   (2*weight-loss)*z-weight*upper)
        minimum = min(margins,default=None)
        assert minimum == expected[k-16]
        print(k,len(margins),minimum)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    replay()
    folder = Path(__file__).resolve().parent / "Order85High19Numerics"
    folder.mkdir(exist_ok=True)
    files = {f"Depth{k}.lean": module(k, *row) for k, *row in prices()}
    files["Certificates.lean"] = "".join(f"import Order85High19Numerics.Depth{k}\n" for k, *_ in prices())
    for name, text in files.items():
        path = folder / name
        if args.check:
            assert path.read_text(encoding="utf8") == text, name
        elif not path.exists() or path.read_text(encoding="utf8") != text:
            path.write_text(text, encoding="utf8")


if __name__ == "__main__":
    main()
