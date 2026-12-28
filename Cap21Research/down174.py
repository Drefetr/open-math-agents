"""Replay the 45 priority prices and certify the last maximiser at 174.

The contact inequality charges each active shortfall. The arithmetic
uses actual-order rows, then shifts packed maxima for the 179 columns.
"""
import argparse
import json
from math import comb
from pathlib import Path
import numpy as np

from paired_domain import PairedDomain
from cert import types, Z
from reach176 import word


def baseline():
    g = Grid()
    seeds = json.loads(Path(__file__).with_name("prices175.json").read_text())
    assert len(seeds) == 45 and sum(len(d["lines"]) for d in seeds) == 571
    best = np.maximum.reduce([g.certificate(d, exact=False)[1] for d in seeds])
    assert best.size == 302250 and (best <= 0).sum() == 16021
    assert best.min() == -44000236
    print("Priority replay at 174: 286229 covered, 16021 residual, 45 directions.", flush=True)
    return best


class Grid(PairedDomain):
    def __init__(self, order=174):
        super().__init__(21, order)
        self.peaks = range(2, 27)
        rows = np.array([r[1:] for r in types(21) if r[0]])
        i = np.arange(len(rows))
        a = rows[:, 2]
        self.stay = i.repeat(a+1)
        self.loss = np.array([j for x in a for j in range(x+1)])
        deleted = np.array([(j, e, B) for j, (_, b, a, q) in enumerate(rows)
                            for e in range(q-7) for B in range(b-a, b+1)])
        ids, self.e, self.B = deleted.T
        self.indexed = rows[np.r_[i, ids]]
        self.offrows = np.array([r[1:] for r in types(21) if not r[0]])
        assert len(i) == self.first and self.final == len(self.indexed)
        assert np.array_equal(3*self.e+2*self.B-26, self.score[self.first:self.final])

    def certificate(self, item, *, exact=True, limits=(30,)):
        p, lines, penalty = item["p"], item["lines"], item["pen"]
        assert type(penalty) is int and 0 <= penalty <= 2*p.get("paid", 0)
        levels = self.peaks
        allowed = set(self.names[:12]) | {"reach", "C"} | {"L"+str(x) for x in limits} | ({"del"} if 20 in limits else set()) | {
            a+str(h) for a in "at" for h in levels}
        assert p.keys() <= allowed
        for key, val in p.items():
            assert type(val) is int and abs(val) <= 8_000_000
            assert val >= 0 or key in ("u", "v", "inactive", "bare")
        assert lines and all(type(v) is int and abs(v) <= 10**9 for l in lines for v in l)
        assert all(r >= -penalty for r, b in lines)
        s, k = self.s, self.k
        rate = p.get("reach", 0)
        counter = p.get("C", 0)
        pv = np.array([p.get(t, 0) for t in self.names[:12]])
        value = pv[3]*self.deficiency - pv[4]*self.degrees
        idle = (value-pv[2]*self.degrees).max(1)
        shift = np.maximum.reduce([(value-r*self.degrees).max(1)-b for r, b in lines])
        width = self.widths[self.stay]-2*self.loss
        seven = self.seven[self.stay]-2*self.loss
        price = np.minimum.reduce([2*b+r*(seven if r < 0 else width) for r, b in lines])
        local = [(x, p.get("L"+str(x), 0)) for x in limits if p.get("L"+str(x), 0)]
        deleted_rate = p.get("del", 0)
        m, b, _, q = self.offrows.T
        holes = (24-m-b)*(23-m-b)*(22-m-b)//6 - 1
        def supply(r):
            return (m-q)*q+2*np.minimum(r, holes)
        idle_contact = (rate+deleted_rate)*supply(20)
        for x, v in local:
            idle_contact += v*supply(x)
        off = (self.I[:, :12]@pv + idle_contact + pv[7]*self.G + pv[8]*self.H).max(1)
        m, b, a, q = self.indexed.T
        paths = 2*(21*b-9*a+m-q)
        links = rate*paths
        base = self.A[:, :12]@pv - 2*pv[4]*self.marked
        supply = (rate+deleted_rate)*(m-q)*q
        supply[self.first:] += deleted_rate*paths[self.first:]
        for x, v in local:
            supply += v*((m-q)*q-np.maximum(0, 2*(self.order-x)-paths))
        sel = slice(self.first, self.final)
        st, pre = self.stay, self.first
        survivor = base[st]+price-pv[5]*self.loss+supply[st]
        bonus = pv[11]+links[st]
        remaining = b[st]-self.loss
        deleted = base[sel]+supply[pre:]
        last = base[self.final:]+supply[pre:]+links[pre:]
        height = 2*self.e+self.B
        late = np.zeros(len(deleted), dtype=int)
        K = 3*pv[6]+pv[9]+pv[10]
        J = pv[10]
        margin, entries = [], []
        for h in reversed(levels):
            u, v = p.get("a"+str(h), 0), p.get("t"+str(h), 0)
            K += u+v
            if u+v:
                def cap(x, B):
                    bound = (h-B)//2
                    return np.maximum(0, np.minimum(q[x]-8, bound))
                survivor += u*cap(st, remaining)+v*cap(st, b[st])
                add = u*cap(sel, self.B)+v*cap(sel, b[sel])
                last += add
                deleted += np.where(height > h, 8*u+(8+a[pre:])*v, add)
                late += (height <= h)*(u+v)
            staymax = (survivor + bonus*(remaining <= h)).max()
            charge = np.minimum(self.e, 8)*late + np.minimum(self.e*late, counter)
            premax = (deleted-charge)[height >= h].max()
            lastmax = last[height == h if exact else height <= h].max()
            gap = s-20-k
            target = (K*(16+8*k) - J*(13*(gap//11)+5*(gap//19)) +
                      19*pv[11]+40*rate*(self.order-s)-counter*(gap//11))
            for x, v in local:
                target -= 2*self.order*np.maximum(0, s-x)*v
            if deleted_rate:
                target += deleted_rate*np.where(k < 20, 2*(self.order-s)*(k+1), -1_000_000)
            upper = ((s-k-1)*(staymax+2*shift[k])+k*premax+lastmax+
                     (self.order-s)*(off[s]+2*idle[k]))
            margin.append(target-upper)
            entries.append([staymax, premax, lastmax, K, J])
        fields = np.array(entries[::-1]).T
        fields[:3] -= 4*(179-self.order)*pv[6]
        data = dict(zip("stay pre last K J off idle shift".split(),
                        fields.tolist()+[x.tolist() for x in (off, idle, shift)]))
        return {**item, **data}, np.stack(margin[::-1])


def select(g, prices):
    data, scores = zip(*(g.certificate(item) for item in prices))
    scores = np.stack(scores)
    assert sum("L30" in d["p"] for d in prices) == 11
    assert scores.shape == (105, 25, 12090)
    best = scores.max(0)
    i, j = np.unravel_index(best.argmin(), best.shape)
    assert best[i, j] > 0
    assert (*g.cells[j], g.peaks[i], scores[:, i, j].argmax(), best[i, j]) == (30, 10, 9, 77, 26179)
    assert sum(len(d["lines"]) for d in data) == 1310
    print(f"Down cover {len(data)} directions, {len(g.cells)} rows, {best.size} cells, "
          f"{scores.size} comparisons, minimum {best[i,j]} at {g.cells[j]} peak {g.peaks[i]}, "
          f"table {scores[:,i,j].argmax()}.", flush=True)
    masks = np.sum((scores > 0)*(1 << np.arange(25))[None, :, None], axis=1).T.tolist()
    for d in data:
        d.update(S=set(), Kset=set(), M=set())
    paths = []
    for j, (s, k) in enumerate(g.cells):
        rem = (1 << 25)-1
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
            d["M"].update(i for i in range(25) if hits >> i & 1)
            path.append(take)
        paths.append(path)

    assert sum(map(len, paths)) == 20392
    print("Selector length", sum(map(len, paths)))
    for d in data:
        for key in ("S", "Kset", "M"):
            d[key] = sorted(d[key])
    return data, paths


def lean_table(i, data):
    p = data["p"]
    slices = []
    for r in range(3, 28):
        v = [0, 0, p.get("a"+str(r-1), 0), p.get("t"+str(r-1), 0)]
        if any(v):
            slices.append("⟨" + ",".join(map(str, [r]+v)) + "⟩")
    names = "u v inactive Z paid F G H root energy reserve".split()
    base = ",".join(str(p.get(k, 0)) for k in names)
    bid = f'⟨⟨{base}, [{", ".join(slices)}]⟩,0⟩'
    lines = [f"⟨{m},{b}⟩" for m, b in data["lines"]]
    direction = f'⟨{bid},{data["pen"]},{lines[0]},[{", ".join(lines[1:])}]⟩'

    direction = f'⟨{direction},{p.get("bare", 0)},{p.get("reach", 0)},{p.get("C", 0)}⟩'

    direction = f'⟨{direction},{p.get("L30", 0)}⟩'

    def pack(name):
        assert max(map(abs, data[name])) <= 10**10
        return hex(sum((10**10+x) << (48*j) for j, x in enumerate(data[name])))

    masks = [hex(sum(1 << (step*j) for j in data[key]))
             for step, key in [(1, "S"), (1, "Kset"), (48, "M")]]
    fields = [direction] + masks + [pack(k) for k in "stay pre last K J off idle shift".split()]
    return f"def table{i} : Table :=\n  ⟨" + ",\n   ".join(fields) + "⟩\n"


def axes():
    for live in [0, 1]:
        def entry(m, b, a, q):
            d = m+b
            holes = min(30, (24-d)*(23-d)*(22-d)//6-1)
            return (m-q)*q+(-max(0, 288-2*(21*b-9*a+m-q)) if live else 2*holes)
        xs = [entry(m, b, a, q) for t, m, b, a, q in types(21) if t == live
              for _ in range((q-7)*(a+1) if t else 1)]
        yield 'active' if live else 'inactive', 'gain y.1', xs


def axis_files():
    # Match the four certified row blocks from Blocks179.
    boundaries = [0, 6969, 13734, 20118, 27132]
    for key, fn, xs in axes():
        text = """import DownFit174
import Blocks179

namespace Erdos151.Cap21.Down.Packed
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word
set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""
        r = max(map(abs, xs))
        if key == "inactive":
            text += (f"def {key} := column false (fun y => {fn}) {r} {word(xs, r)} "
                     "(by decide) (by decide +kernel)\n")
        else:
            for i, (lo, hi) in enumerate(zip(boundaries, boundaries[1:])):
                text += (f"private def {key}{i} := part (fun y => {fn}) {r} z{i} "
                         f"{word(xs[lo:hi], r)} (by decide +kernel)\n")
            text += f"def {key} := liveColumn {key}0 {key}1 {key}2 {key}3 (by decide)\n"
        yield "DownCol"+key, text+"\nend Erdos151.Cap21.Down.Packed\n"


def render(dst, data, paths):
    dst.mkdir(exist_ok=True)
    for module, code in axis_files():
        (dst / (module+".lean")).write_text(code)
    head = ("\nnamespace Erdos151.Cap21.Down\nopen Erdos151.PriceCheck\n"
            "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n")
    column_head = head.replace("Erdos151.PriceCheck", "Erdos151.Cap21.Replay")

    def write(name, text):
        (dst / (name+".lean")).write_text(text+"\nend Erdos151.Cap21.Down\n")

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
    write("Tables174", "import DownTable174\n" + column_head + tables +
          "\ndef choose (j : ℕ) : Table := " + tree(0, 104) + "\n")
    for group in range(35):
        body = "import Tables174\nimport Inputs179\n" + column_head
        for i in range(3*group, 3*group+3):
            body += f"""theorem valid{i} : table{i}.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid{i}

"""
        write(f"Batch174_{group}", body)
    for j in range(20):
        body = "import Tables174\nimport DownSelector174\n" + head
        for s in range(20+j*8, min(28+j*8, 175)):
            start = (s-20)*(s-19)//2
            items = paths[start:start+s-19]
            body += f"""private def tests{s} : List (List ℕ) := {items}
theorem support{s} : Certified choose → ∀ k, 20+k ≤ {s} → Row {s} k := by
  have ok : bandCheck choose {s} 0 tests{s} := by decide +kernel
  have sz : tests{s}.length = {s-19} := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support{s}

"""
        write(f"Band174_{j}", body)
    imports = "".join(f"import Batch174_{j}\n" for j in range(35))
    body = imports + "import DownSelector174\n" + head
    body += "theorem certified : Certified choose := by\n  intro j\n  unfold choose\n"
    write("Certified174", body + tree(0, 104, "  ") + "#print axioms certified\n")
    imports = "".join(f"import Band174_{j}\n" for j in range(20))
    claim = "Certified choose → ∀ k, 20+k ≤ s → Row s k"
    body = imports + "import Certified174\n" + head
    body += f"private theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 174 → {claim} := by\n"
    for s in range(20, 175):
        body += f"  refine closedNext (P := (fun s => {claim})) (l := {s}) (u := 174) support{s} ?_\n"
    body += """  intro s lo hi
  omega

theorem covered174 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi certified k lo
#print axioms covered174
"""
    write("All174", body)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", help="also generate the Lean modules")
    args = parser.parse_args()
    baseline()
    grid = Grid()
    assert min(Z(21, 174, d) for d in range(22)) == 30
    print("Strict degree comparison at 174: minimum 30.")
    prices = json.loads(Path(__file__).with_name("prices174.json").read_text())
    tables, selectors = select(grid, prices)
    if args.output:
        render(args.output, tables, selectors)
