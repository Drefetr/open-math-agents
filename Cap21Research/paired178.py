"""Replay the order-178 grid and generate the kernel certificates.

Only the 64 prices and their supporting lines are inputs. The row maxima,
threshold masks, support selectors and Lean proofs are reconstructed here.
"""
import argparse
import json
from pathlib import Path

import numpy as np

from replay import Domain, DEFAULT
from seven import weights
from cert import types, Z


class Paired(Domain):
    def __init__(self):
        super().__init__(21, 178)
        _, m, b, a, q = np.array([r for r in types(21) if r[0]]).T
        self.widths = m + 2*b
        self.seven = 7 + m - q + 2*b
        # A selected row has q-7 choices of e and a+1 choices of B.
        exterior = (m-q).repeat((q-7)*(a+1))
        self.marked = np.r_[np.zeros_like(m), exterior, exterior]
        assert self.marked.shape == self.score.shape
        assert np.all((self.seven <= self.widths) & (self.widths <= 42))

    def peaks_for(self, prices, credit):
        """Delete thresholds on both sides when r <= m."""
        p = self.prices(prices)
        idx = self.index
        rhs = self.rhs @ p
        active = self.A @ p
        if credit:
            active -= 2*p[idx["paid"]]*self.marked
        off = (self.I @ p + self.G*p[idx["G"]] + self.H*p[idx["H"]]).max(1)
        height = self.score[self.first:self.final]
        for m in self.peaks:
            for j in np.flatnonzero((self.cut == m) & (p != 0)):
                active -= self.A[:, j]*p[j]
                rhs -= self.rhs[:, j]*p[j]
            stay = active[:self.first] + (2*self.exterior <= m+26)*p[idx["reserve"]]
            pre = active[self.first:self.final][height >= m].max()
            last = active[self.final:][height <= m].max()
            yield m, rhs, stay, pre, last, off

    def attached(self, prices, penalty=0):
        """Directly maximise over the two degrees, before using exterior credit."""
        tag = self.deficiency*prices.get("Z", 0) - self.degrees*prices["paid"]
        idle = (tag - self.degrees*prices.get("inactive", 0)).max(1)
        # Enumerate every ordered pair in [0,21]^2, grouped by degree sum.
        by_sum = []
        for t in range(43):
            line = tag[:, max(0, t-21):min(22, t+1)]
            by_sum.append((line + line[:, ::-1]).max(1))
        pairs = np.stack(by_sum)
        if penalty:
            extra = np.array([
                (pairs[:w+1] - penalty*np.maximum(0, v-np.arange(w+1))[:, None]).max(0)
                for w, v in zip(self.widths, self.seven)])
        else:
            extra = np.maximum.accumulate(pairs, 0)[self.widths]
        s, k = self.s, self.k
        margins = []
        for _, rhs, stay, pre, last, off in self.peaks_for(prices, False):
            upper = ((178-s)*(off[s] + 2*idle[k]) + k*pre + last
                     + (s-k-1)*(stay[:, None]+extra).max(0)[k])
            margins.append(rhs-upper)
        return np.stack(margins)

    def residual(self):
        old = json.loads(DEFAULT.read_text())["directions"]
        cuts, prices = weights()
        seven = dict(zip("u v inactive Z paid F G H root energy reserve bare".split(), prices))
        for r, *row in cuts:
            seven.update({f"{t}{r}": x for t, x in zip(("c", "t", "cs", "ts"), row) if x})
        best = np.maximum.reduce([self.margins(p) for p in old])
        initial = (best <= 0).sum()
        best = np.maximum(best, self.attached(seven, 3600))
        second = (best <= 0).sum()
        for p in old:
            np.maximum(best, self.attached(p), out=best)
        remaining = (best <= 0).sum()
        assert (initial, second, remaining) == (6234, 5903, 5756)
        assert (best[:, (60 <= self.s) & (self.s <= 109)] <= 0).sum() == 5050
        assert min(Z(21, 178, d) for d in range(22)) == 158
        print(f"Order 178 uncovered {initial} / {second} / {remaining}, strict comparison 158.",
              flush=True)
        return best

    def certificate(self, item):
        """Compute an upper bound for every group and check every scalar margin."""
        p, pen, lines = item["p"], item["pen"], item["lines"]
        pv = self.prices(p)
        assert type(pen) is int and 0 <= pen <= 2*p["paid"] and 2*pen <= p.get("bare", 0)
        # Domain.check_range bounds the base dot products. Even 3*178 copies
        # of the additional line and fee terms fit within its safety factor.
        assert lines and all(type(v) is int and abs(v) <= 10**9 for line in lines for v in line)
        assert all(slope >= -pen for slope, _ in lines)
        tag = self.deficiency*p.get("Z", 0) - self.degrees*p["paid"]
        idle = (tag - self.degrees*p.get("inactive", 0)).max(1)
        shift = np.maximum.reduce([(tag-self.degrees*r).max(1)-b for r, b in lines])
        cost = np.minimum.reduce([2*b + r*(self.seven if r < 0 else self.widths)
                                  for r, b in lines])
        s, k = self.s, self.k
        gap = s-20-k
        columns, margins = [], []
        for m, rhs, stay, pre, last, off in self.peaks_for(p, True):
            # Independent reconstruction of the two packed target columns.
            K = 3*p.get("F", 0) + p.get("root", 0) + p.get("energy", 0) + sum(pv[self.cut > m])
            J = p.get("energy", 0) + sum(pv[j] for j, name in enumerate(self.names)
                                         if self.cut[j] > m and name[:2] in ("cs", "ts"))
            assert np.array_equal(rhs, K*(16+8*k) - J*(13*(gap//11)+5*(gap//19))
                                  + 19*p.get("reserve", 0))
            bound = (stay+cost).max()
            margins.append(rhs - (s-k-1)*(bound+2*shift[k]) - k*pre - last
                           - (178-s)*(off[s]+2*idle[k]))
            # Lean compares with the shared 179 host columns and charges
            # the corresponding 4*s*F once on the target side.
            delta = 4*p.get("F", 0)
            columns.append([bound-delta, pre-delta, last-delta, K, J])
        values = np.array(columns).T.tolist() + [x.tolist() for x in (off, idle, shift)]
        fields = dict(zip("stay pre last K J off idle shift".split(), values))
        return {**item, **fields}, np.stack(margins)


def select(g, prices):
    data, scores = zip(*(g.certificate(item) for item in prices))
    scores = np.stack(scores)
    assert scores.shape == (64, 37, 12720)
    best = scores.max(0)
    i, j = np.unravel_index(best.argmin(), best.shape)
    assert best[i, j] > 0
    assert (*g.cells[j], g.peaks[i], scores[:, i, j].argmax(), best[i, j]) == (98, 40, -19, 48, 74)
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
    assert sum(map(len, paths)) == 18077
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
        assert max(map(abs, data[name])) <= 10**9
        return hex(sum((10**9+x) << (48*j) for j, x in enumerate(data[name])))

    masks = [hex(sum(1 << (step*j) for j in data[key]))
             for step, key in [(1, "S"), (1, "Kset"), (48, "M")]]
    fields = [direction] + masks + [pack(k) for k in "stay pre last K J off idle shift".split()]
    return f"def table{i} : Table :=\n  ⟨" + ",\n   ".join(fields) + "⟩\n"


def render(dst, data, paths):
    dst.mkdir(exist_ok=True)
    head = ("\nnamespace Erdos151.Cap21.Paired\nopen Erdos151.PriceCheck\n"
            "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n")
    column_head = head.replace("Erdos151.PriceCheck", "Erdos151.Cap21.Replay")

    def write(name, text):
        (dst / (name+".lean")).write_text(text+"\nend Erdos151.Cap21.Paired\n")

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
    write("Tables178", "import PairTable178\n" + column_head + tables +
          "\ndef choose (j : ℕ) : Table := " + tree(0, 63) + "\n")
    for group in range(16):
        body = "import Tables178\nimport Inputs179\n" + column_head
        for i in range(4*group, 4*group+4):
            body += f"""theorem valid{i} : table{i}.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid{i}

"""
        write(f"Batch178_{group}", body)
    for j in range(20):
        body = "import Tables178\nimport PairSelector178\n" + head
        for s in range(20+j*8, min(28+j*8, 179)):
            start = (s-20)*(s-19)//2
            items = paths[start:start+s-19]
            body += f"""private def tests{s} : List (List ℕ) := {items}
theorem support{s} : Certified choose → ∀ k, 20+k ≤ {s} → Row {s} k := by
  have ok : bandCheck choose {s} 0 tests{s} := by decide +kernel
  have sz : tests{s}.length = {s-19} := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support{s}

"""
        write(f"Band178_{j}", body)
    imports = "".join(f"import Batch178_{j}\n" for j in range(16))
    body = imports + "import PairSelector178\n" + head
    body += "theorem certified : Certified choose := by\n  intro j\n  unfold choose\n"
    write("Certified178", body + tree(0, 63, "  ") + "#print axioms certified\n")
    imports = "".join(f"import Band178_{j}\n" for j in range(20))
    claim = "Certified choose → ∀ k, 20+k ≤ s → Row s k"
    body = imports + "import Certified178\n" + head
    body += f"private theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 178 → {claim} := by\n"
    for s in range(20, 179):
        body += f"  refine closedNext (P := (fun s => {claim})) (l := {s}) (u := 178) support{s} ?_\n"
    body += """  intro s lo hi
  omega

theorem covered178 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi certified k lo
#print axioms covered178
"""
    write("All178", body)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", help="also generate the Lean modules")
    args = parser.parse_args()
    grid = Paired()
    grid.residual()
    prices = json.loads(DEFAULT.with_name("prices178.json").read_text())
    tables, selectors = select(grid, prices)
    if args.output:
        render(args.output, tables, selectors)
