"""Reproduce the order-176 contact and shared suffix certificate.

All four row domains are evaluated at the actual order. Lean reuses
the order-179 input columns, so only the final active maxima shift.
"""
import argparse
import json
from math import comb
from pathlib import Path
import numpy as np

from paired_domain import PairedDomain
from cert import types, Z


def capped_grid():
    """Retain the original 112 directions at the new order."""
    g = PairedDomain(21, 176)
    for r in g.thresholds:
        for name in ("c", "t"):
            j = g.index[f"{name}s{r}"]
            base = g.A[:, g.index[f"{name}{r}"]]
            loss = base - g.A[:, j]
            assert np.all((loss % 2 == 0) & (0 <= loss) & (loss <= 26))
            g.A[:, j] = base - np.minimum(8, loss//2)
            g.rhs[:, j] = 16+8*g.k
    g.check_range()
    return g


def baseline(g):
    from capped177 import Capped
    items = json.loads(Path(__file__).with_name("prices177.json").read_text())
    assert len(items) == 112
    # The second return value uses actual-order host coefficients only.
    best = np.full((37, len(g.cells)), np.iinfo(np.int64).min)
    for item in items:
        np.maximum(best, Capped.certificate(g, item)[1], out=best)
    assert best.size == 458911 and (best <= 0).sum() == 25406
    print("Capped replay at 176: 433505 covered, 25406 residual, 112 directions.", flush=True)
    return best


class Grid(PairedDomain):
    def __init__(self):
        super().__init__(21, 176)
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
        allowed = set(self.names[:12]) | {"reach", "C"} | {
            a+str(h) for a in "at" for h in range(3, 40)}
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
        height = 3*self.e+2*self.B
        late = np.zeros(len(deleted), dtype=int)
        K = 3*pv[6]+pv[9]+pv[10]
        J = pv[10]
        margin, entries = [], []
        for h in range(39, 2, -1):
            u, v = p.get("a"+str(h), 0), p.get("t"+str(h), 0)
            K += u+v
            if u+v:
                def cap(x, B):
                    return np.maximum(0, np.minimum(q[x]-8, (h-2*B)//3))
                survivor += u*cap(st, remaining)+v*cap(st, b[st])
                add = u*cap(sel, self.B)+v*cap(sel, b[sel])
                last += add
                deleted += np.where(height > h, 8*u+(8+a[pre:])*v, add)
                late += (height <= h)*(u+v)
            staymax = (survivor + bonus*(2*remaining <= h)).max()
            charge = np.minimum(self.e, 8)*late + np.minimum(self.e*late, counter)
            premax = (deleted-charge)[height >= h].max()
            lastmax = last[height <= h].max()
            gap = s-20-k
            target = (K*(16+8*k) - J*(13*(gap//11)+5*(gap//19)) +
                      19*pv[11]+40*rate*(176-s)-counter*(gap//11))
            upper = ((s-k-1)*(staymax+2*shift[k])+k*premax+lastmax+
                     (176-s)*(off[s]+2*idle[k]))
            margin.append(target-upper)
            entries.append([staymax, premax, lastmax, K, J])
        fields = np.array(entries[::-1]).T
        fields[:3] -= 12*pv[6]
        data = dict(zip("stay pre last K J off idle shift".split(),
                        fields.tolist()+[x.tolist() for x in (off, idle, shift)]))
        return {**item, **data}, np.stack(margin[::-1])


def reprice(item):
    def key(name):
        if name.startswith(("cs", "ts")):
            return ("a" if name[0] == "c" else "t")+str(int(name[2:])+25)
        return name
    return {**item, "p": {key(n): x for n, x in item["p"].items()}}


def select(g, prices, original):
    data, scores = zip(*(g.certificate(item) for item in prices))
    scores = np.stack(scores)
    assert scores.shape == (90, 37, 12403)
    best = scores.max(0)
    i, j = np.unravel_index(best.argmin(), best.shape)
    assert best[i, j] > 0
    assert (*g.cells[j], g.peaks[i], scores[:, i, j].argmax(), best[i, j]) == (71, 36, -18, 32, 113856)
    hits = scores > 0
    assert (hits & (hits.sum(0) == 1)).any(axis=(1, 2)).all()
    # Measure dependence within this particular cover, without asserting
    # that a different choice of prices would need the same terms.
    old = json.loads(Path(__file__).with_name("prices177.json").read_text())
    assert [i for i, x in enumerate(old) if reprice(x) in prices] == [0, 2, 5, 12, 44, 72]
    free = [j for j, x in enumerate(prices) if not x["p"].get("reach", 0)]
    assert len(free) == 18 and ((original <= 0) & ~hits[free].any(0)).sum() == 11579
    assert sum(len(d["lines"]) for d in data) == 1169
    print(f"Reach cover {len(data)} directions, {len(g.cells)} rows, {best.size} cells, "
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

    assert sum(map(len, paths)) == 19641
    print("Selector length", sum(map(len, paths)))
    for d in data:
        for key in ("S", "Kset", "M"):
            d[key] = sorted(d[key])
    return data, paths


def lean_table(i, data):
    p = data["p"]
    slices = []
    for r in range(-22, 15):
        v = [0, 0, p.get("a"+str(r+25), 0), p.get("t"+str(r+25), 0)]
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


def literal(digits):
    """Split large numerals into a balanced tree of shifts and additions."""
    if len(digits) <= 1600:
        return "0x"+digits
    j = len(digits)//2
    return f"(({literal(digits[:j])} <<< {4*(len(digits)-j)}) + {literal(digits[j:])})"


def word(values, radius):
    digits = "".join(f"{radius+i:012x}" for i in reversed(values))
    return f"(({literal(digits)} : ℕ) : ℤ)"


def axes():
    act = [(m, b, a, q, e, B) for t, m, b, a, q in types(21) if t
           for e in range(q-7) for B in range(b-a, b+1)]
    off = [(m, b, a, q) for t, m, b, a, q in types(21) if not t]
    assert len(act) == 27132 and len(off) == 12188
    yield "inactive", "supply y.1", [q*(m-q)+2*min(20, comb(24-m-b, 3)-1) for m, b, a, q in off]
    yield "active", "supply y.1", [q*(m-q) for m, b, a, q, e, B in act]
    yield "paths", "links y.1", [2*(21*b-9*a+m-q) for m, b, a, q, e, B in act]
    yield "loss", "(y.1.b:ℤ)-y.2.2", [b-B for m, b, a, q, e, B in act]
    yield "ex", "y.2.1", [e for m, b, a, q, e, B in act]
    for j in range(3):
        yield f"step{j}", f"(({j}:ℤ)-1+2*(13-y.2.2))/3", [(j+25-2*B)//3 for *_, B in act]


def axis_files():
    # Match the four certified row blocks from Blocks179.
    boundaries = [0, 6969, 13734, 20118, 27132]
    for key, fn, xs in axes():
        text = """import TwentyReach
import Blocks179

namespace Erdos151.Cap21.Reach.Packed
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
        yield "ReachCol"+key, text+"\nend Erdos151.Cap21.Reach.Packed\n"


def render(dst, data, paths):
    dst.mkdir(exist_ok=True)
    for module, code in axis_files():
        (dst / (module+".lean")).write_text(code)
    head = ("\nnamespace Erdos151.Cap21.Reach\nopen Erdos151.PriceCheck\n"
            "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n")
    column_head = head.replace("Erdos151.PriceCheck", "Erdos151.Cap21.Replay")

    def write(name, text):
        (dst / (name+".lean")).write_text(text+"\nend Erdos151.Cap21.Reach\n")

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
    write("Tables176", "import ReachTable176\n" + column_head + tables +
          "\ndef choose (j : ℕ) : Table := " + tree(0, 89) + "\n")
    for group in range(30):
        body = "import Tables176\nimport Inputs179\n" + column_head
        for i in range(3*group, 3*group+3):
            body += f"""theorem valid{i} : table{i}.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid{i}

"""
        write(f"Batch176_{group}", body)
    for j in range(20):
        body = "import Tables176\nimport ReachSelector176\n" + head
        for s in range(20+j*8, min(28+j*8, 177)):
            start = (s-20)*(s-19)//2
            items = paths[start:start+s-19]
            body += f"""private def tests{s} : List (List ℕ) := {items}
theorem support{s} : Certified choose → ∀ k, 20+k ≤ {s} → Row {s} k := by
  have ok : bandCheck choose {s} 0 tests{s} := by decide +kernel
  have sz : tests{s}.length = {s-19} := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support{s}

"""
        write(f"Band176_{j}", body)
    imports = "".join(f"import Batch176_{j}\n" for j in range(30))
    body = imports + "import ReachSelector176\n" + head
    body += "theorem certified : Certified choose := by\n  intro j\n  unfold choose\n"
    write("Certified176", body + tree(0, 89, "  ") + "#print axioms certified\n")
    imports = "".join(f"import Band176_{j}\n" for j in range(20))
    claim = "Certified choose → ∀ k, 20+k ≤ s → Row s k"
    body = imports + "import Certified176\n" + head
    body += f"private theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 176 → {claim} := by\n"
    for s in range(20, 177):
        body += f"  refine closedNext (P := (fun s => {claim})) (l := {s}) (u := 176) support{s} ?_\n"
    body += """  intro s lo hi
  omega

theorem covered176 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi certified k lo
#print axioms covered176
"""
    write("All176", body)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", help="also generate the Lean modules")
    args = parser.parse_args()
    original = baseline(capped_grid())
    grid = Grid()
    assert min(Z(21, 176, d) for d in range(22)) == 92
    print("Strict degree comparison at 176: minimum 92.")
    prices = json.loads(Path(__file__).with_name("prices176.json").read_text())
    tables, selectors = select(grid, prices, original)
    if args.output:
        render(args.output, tables, selectors)
