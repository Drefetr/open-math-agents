"""Reproduce both peak rules at order 175 and generate the priority certificate.

Evaluate rows at the actual order. For the Lean columns at 179 subtract
the shift 4(179-175)F from each of the three active maxima.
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
    g = Grid(priority=False)
    items = json.loads(Path(__file__).with_name("prices176.json").read_text())
    assert len(items) == 90 and sum(len(x["lines"]) for x in items) == 1169
    scores = np.stack([g.certificate(item)[1] for item in items])
    assert scores.shape == (90, 37, 12246)
    best = scores.max(0)
    assert (best <= 0).sum() == 24678 and best.min() == -29278784
    i, j = np.unravel_index(best.argmin(), best.shape)
    assert (*g.cells[j], g.peaks[i]) == (155, 44, -23)
    print("Reach replay at 175: 428424 covered, 24678 residual, 90 directions.", flush=True)
    return best


class Grid(PairedDomain):
    def __init__(self, priority=True):
        super().__init__(21, 175)
        self.priority = priority
        if priority:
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

    def certificate(self, item):
        p, lines, penalty = item["p"], item["lines"], item["pen"]
        assert type(penalty) is int and 0 <= penalty <= 2*p.get("paid", 0)
        levels = range(2, 27) if self.priority else range(3, 40)
        allowed = set(self.names[:12]) | {"reach", "C"} | {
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
        m, b, _, q = self.offrows.T
        holes = np.array([min(20, comb(24-int(d), 3)-1) for d in m+b])
        off = (self.I[:, :12]@pv + rate*((m-q)*q+2*holes) +
               pv[7]*self.G + pv[8]*self.H).max(1)
        m, b, a, q = self.indexed.T
        links = 2*rate*(21*b-9*a+m-q)
        base = self.A[:, :12]@pv - 2*pv[4]*self.marked
        supply = rate*(m-q)*q
        sel = slice(self.first, self.final)
        st, pre = self.stay, self.first
        survivor = base[st]+price-pv[5]*self.loss+supply[st]
        bonus = pv[11]+links[st]
        remaining = b[st]-self.loss
        deleted = base[sel]+supply[pre:]
        last = base[self.final:]+supply[pre:]+links[pre:]
        height = 2*self.e+self.B if self.priority else 3*self.e+2*self.B
        late = np.zeros(len(deleted), dtype=int)
        K = 3*pv[6]+pv[9]+pv[10]
        J = pv[10]
        margin, entries = [], []
        for h in reversed(levels):
            u, v = p.get("a"+str(h), 0), p.get("t"+str(h), 0)
            K += u+v
            if u+v:
                def cap(x, B):
                    bound = (h-B)//2 if self.priority else (h-2*B)//3
                    return np.maximum(0, np.minimum(q[x]-8, bound))
                survivor += u*cap(st, remaining)+v*cap(st, b[st])
                add = u*cap(sel, self.B)+v*cap(sel, b[sel])
                last += add
                deleted += np.where(height > h, 8*u+(8+a[pre:])*v, add)
                late += (height <= h)*(u+v)
            staymax = (survivor + bonus*((remaining if self.priority else 2*remaining) <= h)).max()
            charge = np.minimum(self.e, 8)*late + np.minimum(self.e*late, counter)
            premax = (deleted-charge)[height >= h].max()
            lastmax = last[height <= h].max()
            gap = s-20-k
            target = (K*(16+8*k) - J*(13*(gap//11)+5*(gap//19)) +
                      19*pv[11]+40*rate*(175-s)-counter*(gap//11))
            upper = ((s-k-1)*(staymax+2*shift[k])+k*premax+lastmax+
                     (175-s)*(off[s]+2*idle[k]))
            margin.append(target-upper)
            entries.append([staymax, premax, lastmax, K, J])
        fields = np.array(entries[::-1]).T
        fields[:3] -= 16*pv[6]
        data = dict(zip("stay pre last K J off idle shift".split(),
                        fields.tolist()+[x.tolist() for x in (off, idle, shift)]))
        return {**item, **data}, np.stack(margin[::-1])


def select(g, prices):
    data, scores = zip(*(g.certificate(item) for item in prices))
    scores = np.stack(scores)
    assert scores.shape == (45, 25, 12246)
    best = scores.max(0)
    i, j = np.unravel_index(best.argmin(), best.shape)
    assert best[i, j] >= 1_000_000
    assert (*g.cells[j], g.peaks[i], scores[:, i, j].argmax(), best[i, j]) == (79, 30, 2, 9, 1036884)
    assert sum(len(d["lines"]) for d in data) == 571
    print(f"Priority cover {len(data)} directions, {len(g.cells)} rows, {best.size} cells, "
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

    assert sum(map(len, paths)) == 17930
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

    def pack(name):
        assert max(map(abs, data[name])) <= 10**10
        return hex(sum((10**10+x) << (48*j) for j, x in enumerate(data[name])))

    masks = [hex(sum(1 << (step*j) for j in data[key]))
             for step, key in [(1, "S"), (1, "Kset"), (48, "M")]]
    fields = [direction] + masks + [pack(k) for k in "stay pre last K J off idle shift".split()]
    return f"def table{i} : Table :=\n  ⟨" + ",\n   ".join(fields) + "⟩\n"


def axes():
    act = [(b, B) for t, m, b, a, q in types(21) if t
           for e in range(q-7) for B in range(b-a, b+1)]
    assert len(act) == 27132
    yield "bare", "y.2.2", [B for b, B in act]
    for j in range(2):
        yield f"now{j}", f"(({j}:ℤ)-1-y.2.2)/2", [(j-1-B)//2 for b, B in act]
        yield f"start{j}", f"(({j}:ℤ)-1-y.1.b)/2", [(j-1-b)//2 for b, B in act]


def axis_files():
    # Match the four certified row blocks from Blocks179.
    boundaries = [0, 6969, 13734, 20118, 27132]
    for key, fn, xs in axes():
        text = """import Blocks179

namespace Erdos151.Cap21.Priority.Packed
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word
set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""
        r = max(map(abs, xs))
        for i, (lo, hi) in enumerate(zip(boundaries, boundaries[1:])):
            text += (f"private def {key}{i} := part (fun y => {fn}) {r} z{i} "
                     f"{word(xs[lo:hi], r)} (by decide +kernel)\n")
        text += f"def {key} := liveColumn {key}0 {key}1 {key}2 {key}3 (by decide)\n"
        yield "PriorityCol"+key, text+"\nend Erdos151.Cap21.Priority.Packed\n"


def render(dst, data, paths):
    dst.mkdir(exist_ok=True)
    for module, code in axis_files():
        (dst / (module+".lean")).write_text(code)
    head = ("\nnamespace Erdos151.Cap21.Priority\nopen Erdos151.PriceCheck\n"
            "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n")
    column_head = head.replace("Erdos151.PriceCheck", "Erdos151.Cap21.Replay")

    def write(name, text):
        (dst / (name+".lean")).write_text(text+"\nend Erdos151.Cap21.Priority\n")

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
    write("Tables175", "import PriorityTable175\n" + column_head + tables +
          "\ndef choose (j : ℕ) : Table := " + tree(0, 44) + "\n")
    for group in range(15):
        body = "import Tables175\nimport Inputs179\n" + column_head
        for i in range(3*group, 3*group+3):
            body += f"""theorem valid{i} : table{i}.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid{i}

"""
        write(f"Batch175_{group}", body)
    for j in range(20):
        body = "import Tables175\nimport PrioritySelector175\n" + head
        for s in range(20+j*8, min(28+j*8, 176)):
            start = (s-20)*(s-19)//2
            items = paths[start:start+s-19]
            body += f"""private def tests{s} : List (List ℕ) := {items}
theorem support{s} : Certified choose → ∀ k, 20+k ≤ {s} → Row {s} k := by
  have ok : bandCheck choose {s} 0 tests{s} := by decide +kernel
  have sz : tests{s}.length = {s-19} := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support{s}

"""
        write(f"Band175_{j}", body)
    imports = "".join(f"import Batch175_{j}\n" for j in range(15))
    body = imports + "import PrioritySelector175\n" + head
    body += "theorem certified : Certified choose := by\n  intro j\n  unfold choose\n"
    write("Certified175", body + tree(0, 44, "  ") + "#print axioms certified\n")
    imports = "".join(f"import Band175_{j}\n" for j in range(20))
    claim = "Certified choose → ∀ k, 20+k ≤ s → Row s k"
    body = imports + "import Certified175\n" + head
    body += f"private theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 175 → {claim} := by\n"
    for s in range(20, 176):
        body += f"  refine closedNext (P := (fun s => {claim})) (l := {s}) (u := 175) support{s} ?_\n"
    body += """  intro s lo hi
  omega

theorem covered175 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi certified k lo
#print axioms covered175
"""
    write("All175", body)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", help="also generate the Lean modules")
    args = parser.parse_args()
    baseline()
    grid = Grid()
    assert min(Z(21, 175, d) for d in range(22)) == 59
    print("Strict degree comparison at 175: minimum 59.")
    prices = json.loads(Path(__file__).with_name("prices175.json").read_text())
    tables, selectors = select(grid, prices)
    if args.output:
        render(args.output, tables, selectors)
