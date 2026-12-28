"""Replay the order-177 grid and generate the kernel certificates.

Only the 112 prices and their supporting lines are inputs. The row maxima,
threshold masks, support selectors and Lean proofs are reconstructed here.
"""
import argparse
import json
from pathlib import Path

import numpy as np

from paired_domain import PairedDomain
from cert import Z


class Capped(PairedDomain):
    """Apply the independent loss to each high-score prefix."""
    def __init__(self):
        super().__init__(21, 177)
        # For an early deletion the difference is zero. For a late
        # deletion the previous difference was 2*e. All other labels
        # have difference zero.
        for r in self.thresholds:
            for t in ("c", "t"):
                base = self.index[f"{t}{r}"]
                late = self.index[f"{t}s{r}"]
                diff = self.A[:, base] - self.A[:, late]
                assert np.all((diff % 2 == 0) & (0 <= diff) & (diff <= 26))
                self.A[:, late] = self.A[:, base] - np.minimum(8, diff//2)
                self.rhs[:, late] = self.rhs[:, base]
        self.check_range()

    def certificate(self, item):
        """Compute an upper bound for every group and check every scalar margin."""
        p, pen, lines = item["p"], item["pen"], item["lines"]
        pv = self.prices(p)
        assert type(pen) is int and 0 <= pen <= 2*p.get("paid", 0) and 2*pen <= p.get("bare", 0)
        # Domain.check_range bounds the base dot products. Even 3*order copies
        # of the additional line and fee terms fit within its safety factor.
        assert lines and all(type(v) is int and abs(v) <= 10**9 for line in lines for v in line)
        assert all(slope >= -pen for slope, _ in lines)
        tag = self.deficiency*p.get("Z", 0) - self.degrees*p.get("paid", 0)
        idle = (tag - self.degrees*p.get("inactive", 0)).max(1)
        shift = np.maximum.reduce([(tag-self.degrees*r).max(1)-b for r, b in lines])
        cost = np.minimum.reduce([2*b + r*(self.seven if r < 0 else self.widths)
                                  for r, b in lines])
        s, k = self.s, self.k
        gap = s-self.q-k
        columns, margins = [], []
        for m, rhs, stay, pre, last, off in self.peaks_for(p, True):
            # Independent reconstruction of the two packed target columns.
            K = 3*p.get("F", 0) + p.get("root", 0) + p.get("energy", 0) + sum(pv[self.cut > m])
            J = p.get("energy", 0)
            assert np.array_equal(rhs, K*(self.beta+8*k)
                                  - J*(self.width*(gap//11) +
                                       max(0, self.cap-self.beta)*(gap//(self.q-1)))
                                  + (self.q-1)*p.get("reserve", 0))
            bound = (stay+cost).max()
            margins.append(rhs - (s-k-1)*(bound+2*shift[k]) - k*pre - last
                           - (self.order-s)*(off[s]+2*idle[k]))
            columns.append([bound, pre, last, K, J])
        values = np.array(columns).T.tolist() + [x.tolist() for x in (off, idle, shift)]
        fields = dict(zip("stay pre last K J off idle shift".split(), values))
        # Only active rows need to move back to the order-179 columns.
        for name in ("stay", "pre", "last"):
            fields[name] = [x-8*p.get("F", 0) for x in fields[name]]
        return {**item, **fields}, np.stack(margins)


def select(g, prices):
    data, scores = zip(*(g.certificate(item) for item in prices))
    scores = np.stack(scores)
    assert scores.shape == (112, 37, 12561)
    best = scores.max(0)
    i, j = np.unravel_index(best.argmin(), best.shape)
    assert best[i, j] > 0
    assert (*g.cells[j], g.peaks[i], scores[:, i, j].argmax(), best[i, j]) == (77, 34, -23, 66, 11644)
    assert sum(len(d["lines"]) for d in data) == 1550
    print(f"Paired cover {len(data)} directions, {len(g.cells)} rows, {best.size} cells, "
          f"{scores.size} comparisons, minimum {best[i,j]} at {g.cells[j]} peak {g.peaks[i]}, "
          f"table {scores[:,i,j].argmax()}.", flush=True)
    masks = np.sum((scores > 0)*(1 << np.arange(37))[None, :, None], axis=1).T.tolist()
    for d in data:
        d.update(S=set(), Kset=set(), M=set())
    paths = []
    for j, (s, k) in enumerate(g.cells):
        rem = (1 << 37)-1
        path = []
        while rem:
            def rank(n):
                return ((masks[j][n] & rem).bit_count(),
                        (s in data[n]["S"]) + (k in data[n]["Kset"]))
            take = max(range(len(data)), key=rank)
            hits = masks[j][take] & rem
            assert hits
            rem -= hits
            d = data[take]
            d["S"].add(s)
            d["Kset"].add(k)
            d["M"].update(i for i in range(37) if hits >> i & 1)
            path.append(take)
        paths.append(path)
    assert sum(map(len, paths)) == 15874
    print("Selector length", sum(map(len, paths)))
    for d in data:
        for key in ("S", "Kset", "M"):
            d[key] = sorted(d[key])
    return data, paths


def lean_table(i, data):
    p = data["p"]
    slices = []
    for r in range(-22, 14):
        v = [p.get(name+str(r), 0) for name in ("c", "t", "cs", "ts")]
        if any(v):
            slices.append("⟨" + ",".join(map(str, [r]+v)) + "⟩")
    names = "u v inactive Z paid F G H root energy reserve".split()
    base = ",".join(str(p.get(k, 0)) for k in names)
    bid = f'⟨⟨{base}, [{", ".join(slices)}]⟩,{p.get("bare", 0)}⟩'
    lines = [f"⟨{m},{b}⟩" for m, b in data["lines"]]
    direction = f'⟨{bid},{data["pen"]},{lines[0]},[{", ".join(lines[1:])}]⟩'

    def pack(name):
        assert max(map(abs, data[name])) <= 2*10**9
        return hex(sum((2*10**9+x) << (48*j) for j, x in enumerate(data[name])))

    masks = [hex(sum(1 << (step*j) for j in data[key]))
             for step, key in [(1, "S"), (1, "Kset"), (48, "M")]]
    fields = [direction] + masks + [pack(k) for k in "stay pre last K J off idle shift".split()]
    return f"def table{i} : Table :=\n  ⟨" + ",\n   ".join(fields) + "⟩\n"


def render(dst, data, paths):
    dst.mkdir(exist_ok=True)
    head = ("\nnamespace Erdos151.Cap21.Capped\nopen Erdos151.PriceCheck\n"
            "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n")
    column_head = head.replace("Erdos151.PriceCheck", "Erdos151.Cap21.Replay")

    def write(name, text):
        (dst / (name+".lean")).write_text(text+"\nend Erdos151.Cap21.Capped\n")

    def tree(left, right, indent=None):
        # Produce the selector and its case split with the same balanced tree.
        if left == right:
            if indent is None:
                return f"table{left}"
            return indent + f"exact ⟨Replay.inputs,valid{left}⟩\n"
        mid = (left+right)//2
        if indent is None:
            return f"(if j ≤ {mid} then {tree(left, mid)} else {tree(mid+1, right)})"
        return (indent + "split\n" + indent + "·\n" + tree(left, mid, indent+"  ")
                + indent + "·\n" + tree(mid+1, right, indent+"  "))

    tables = "\n".join(lean_table(i, d) for i, d in enumerate(data))
    write("Tables177", "import CappedTable177\n" + column_head + tables +
          "\ndef choose (j : ℕ) : Table := " + tree(0, 111) + "\n")
    for group in range(28):
        body = "import Tables177\nimport Inputs179\n" + column_head
        for i in range(4*group, 4*group+4):
            body += f"""theorem valid{i} : table{i}.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid{i}

"""
        write(f"Batch177_{group}", body)
    for j in range(20):
        body = "import Tables177\nimport CappedSelector177\n" + head
        for s in range(20+j*8, min(28+j*8, 178)):
            start = (s-20)*(s-19)//2
            items = paths[start:start+s-19]
            body += f"""private def tests{s} : List (List ℕ) := {items}
theorem support{s} : Certified choose → ∀ k, 20+k ≤ {s} → Row {s} k := by
  have ok : bandCheck choose {s} 0 tests{s} := by decide +kernel
  have sz : tests{s}.length = {s-19} := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support{s}

"""
        write(f"Band177_{j}", body)
    imports = "".join(f"import Batch177_{j}\n" for j in range(28))
    body = imports + "import CappedSelector177\n" + head
    body += "theorem certified : Certified choose := by\n  intro j\n  unfold choose\n"
    write("Certified177", body + tree(0, 111, "  ") + "#print axioms certified\n")
    imports = "".join(f"import Band177_{j}\n" for j in range(20))
    claim = "Certified choose → ∀ k, 20+k ≤ s → Row s k"
    body = imports + "import Certified177\n" + head
    body += f"private theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 177 → {claim} := by\n"
    for s in range(20, 178):
        body += f"  refine closedNext (P := (fun s => {claim})) (l := {s}) (u := 177) support{s} ?_\n"
    body += """  intro s lo hi
  omega

theorem covered177 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi certified k lo
#print axioms covered177
"""
    write("All177", body)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", help="also generate the Lean modules")
    args = parser.parse_args()
    grid = Capped()
    assert min(Z(21, 177, d) for d in range(22)) == 125
    prices = json.loads(Path(__file__).with_name("prices177.json").read_text())
    tables, selectors = select(grid, prices)
    if args.output:
        render(args.output, tables, selectors)
