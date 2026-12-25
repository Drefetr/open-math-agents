"""Generate and replay the 23-inactive certificates and auxiliary potential."""
import argparse
from pathlib import Path

from GeneralComparisonProbe import SEEDS, allowance
from GenerateOrder85Certificates import table as table6
from GenerateOrder85High26 import OPTIONS, cases, emit_potential
from GenerateOrder85High24 import prices as old_prices, table5


def prices():
    for k, floor, baseline, main, inactive in old_prices():
        yield k, floor, baseline, (1, 205) if k == 23 else main, inactive


def even_table(k, weight, loss):
    assert (weight, loss) == (4, 3)
    rows = []
    for j in range(k+1):
        limit = 277-(18+8*k)+14*(k-j)
        rows.append([
            112-8*min(5,g//27)+5*(min(5,g//27)%2) if j == 0 else
            min(4*(40-4*s)-3*b+rows[j-1][g+14-2*s-b]
                for s in range(min(5,g//(27+j))+1) for b in range(7-s))
            for g in range(limit+1)
        ])
    return rows


def module(k, floor, baseline, main, inactive):
    a, u = main
    t, v = inactive
    weight, loss = 84-k-2*a, 4*(t-a)
    fresh = k in (23, 28)
    text = ["import Order85High23Numerics"]
    if not fresh:
        text += [f"import Order85High24Numerics.Depth{k}"]
    args = [floor, a, u, t, v, *baseline]
    text += ["", f"namespace Order85Numerics.High23.Depth{k}", "", "open Order85Numerics.High26 (Prices)\nopen Order85Numerics.High24 (Potential)", "",
             f"def prices : Prices := ⟨{', '.join(map(str, args))}⟩", ""]
    if fresh:
        text += [line.replace("verifyRow ", "Order85Numerics.High24.verifyRow ")
                      .replace("verifyRow_of_slices", "Order85Numerics.High24.verifyRow_of_slices")
                 for line in emit_potential(k, weight, loss, table5)]
    else:
        text += [f"def potential : Potential {k} {weight} {loss} :=",
                 f"  Order85Numerics.High24.Depth{k}.potential", ""]
    blocks = (277-(18+8*k)+4)//4
    disjunction, patterns = cases(blocks)
    text += OPTIONS + [f"def certificate : Certificate {k} prices where", "  potential := potential",
             "  margins := by", f"    apply margins_of_slices (b := {blocks}) (by decide)",
             "    intro i hi",
             f"    rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel", "",
             f"end Order85Numerics.High23.Depth{k}", ""]
    return '\n'.join(text)


def replay():
    expected = [2340,1802,1128,785,592,120,-40,8,32,116,156,358,732,1086,1528,2010,2112]
    checked_expected = expected.copy()
    checked_expected[5] = 50
    checked_expected[13:] = [202,680,1024,1124]
    for k, floor, baseline, (a,u), (t,v) in prices():
        m = 84-k
        weight, loss = m-2*a, 4*(t-a)
        assert 0 <= loss <= weight and 4*(v-u)+10*loss >= 0
        assert all(s*d+b <= d*d+SEEDS[13][m-d-1]
                   for s,b in [baseline,(a,u),(t,v)] for d in range(15))
        assert (m-2*baseline[0])*(floor-1) < m*baseline[1]
        root = table5(k, weight, loss)[k]
        base = 18+8*k
        checked_root = root if 22 <= k <= 28 else table6(k, weight, loss)[k]
        margins = []
        checked_margins = []
        for d in range(base,278):
            y = (4988-18*d)//28
            upper = 1700+2*y-d
            for b in range(base,d+1):
                g, z = d-b, b-base
                if 4*floor+40*(k+1)-2*z-2*allowance(14,27,k,g) <= upper:
                    fixed = 4*(m*u+(v-u)*23)+loss*(230+y)-(2*weight-loss)*z-weight*upper
                    margin = fixed+root[g]
                    if margin <= 0:
                        assert (k,d,b,g,z,y,upper,root[g]) == (22,194,194,0,0,53,1612,38736)
                    margins.append(margin)
                    checked_margins.append(fixed+checked_root[g])
        minimum = min(margins)
        assert minimum == expected[k-16]
        checked_minimum = min(checked_margins)
        assert checked_minimum == checked_expected[k-16]
        print(k, len(margins), minimum, checked_minimum)


    exceptions = [(L,p,j) for L in range(0,11,2) for p in range(652,709-L,2)
                  for j in range(max(0,(60*p-38736)//56+1))
                  if all(62*215+(v-215)*23+(t-1)*(283-(L//2 if L<6 else L)-j)
                         <= 60*((1612-L-p)//4) for t,v in [(15,93),(13,115),(16,82)])]
    assert exceptions == [(0,668,24),(0,672,28)]
    extra = even_table(22,4,3)[22][0]
    assert extra == 2607 and all(4*p-3*j < extra for _,p,j in exceptions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    replay()
    folder = Path(__file__).resolve().parent / "Order85High23Numerics"
    folder.mkdir(exist_ok=True)
    files = {f"Depth{k}.lean": module(k, *row) for k, *row in prices()}
    files["Certificates.lean"] = "".join(f"import Order85High23Numerics.Depth{k}\n" for k, *_ in prices())
    files["Extra22.lean"] = "\n".join([
        "import Order85High23Numerics", "",
        "namespace Order85Numerics.High23.EvenTerminal.Extra22", "",
        *emit_potential(22,4,3,even_table),
        "end Order85Numerics.High23.EvenTerminal.Extra22", ""])
    for name, text in files.items():
        path = folder / name
        if args.check:
            assert path.read_text(encoding="utf8") == text, name
        elif not path.exists() or path.read_text(encoding="utf8") != text:
            path.write_text(text, encoding="utf8")


if __name__ == "__main__":
    main()
