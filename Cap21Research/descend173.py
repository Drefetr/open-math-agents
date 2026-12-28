"""Exact terminal price replay at order 173, with a finite split at small supports."""

from pathlib import Path
import argparse
import json
import numpy as np
import down174
import nested173
from comparison import pure_floor
from cert import Z, bill, types
from priority175 import word

ROOT = Path(__file__).resolve().parent
N = 173
BILL = np.array([[bill(21, d, b) for b in range(22)] for d in range(22)])


class Grid(down174.Grid):
    def __init__(self, unit, fine=False):
        super().__init__(173)
        self.unit = unit
        self.peaks = range(unit, 13 * unit + 1)
        for k in range(1, 28):
            scale = 16 if fine and k == 8 else 256
            self.deficiency[k] = [-(-z // scale) for z in nested173.line(172 - k)]

    def certificate(self, item):
        p, lines, penalty = item["p"], item["lines"], item["pen"]
        assert type(penalty) is int and 0 <= penalty <= 2 * p.get("paid", 0)
        levels = self.peaks
        special = "case" in item
        extra = {"n21", "upper", "lower"} if special else set()
        extra |= {"one", "C", "reach"}
        extra |= {f"Y{x}_{y}" for x in (0, 4, 6, 8, 10, 12) for y in (12, 16, 18, 19, 20)}
        assert p.keys() <= set(self.names[:12]) | extra | {a + str(h) for a in "at" for h in levels}
        assert 0 <= item.get("band", 0) <= 173
        for key, val in p.items():
            assert type(val) is int and abs(val) <= 8_000_000
            assert val >= 0 or key in ("u", "v", "inactive", "bare")
        assert lines and all(type(v) is int and abs(v) <= 10**10 for l in lines for v in l)
        assert all(r >= -penalty for r, b in lines)
        s, k = self.s, self.k
        rate = p.get("reach", 0)
        counter = p.get("C", 0)
        pv = np.array([p.get(t, 0) for t in self.names[:12]])
        value = pv[3] * self.deficiency - pv[4] * self.degrees
        idle = (value - pv[2] * self.degrees).max(1)
        shift = np.maximum.reduce([(value - r * self.degrees).max(1) - b for r, b in lines])
        width = self.widths[self.stay] - 2 * self.loss
        seven = self.seven[self.stay] - 2 * self.loss
        price = np.minimum.reduce([2 * b + r * (seven if r < 0 else width) for r, b in lines])
        m, b, _, q = self.offrows.T
        holes = (24 - m - b) * (23 - m - b) * (22 - m - b) // 6 - 1

        def supply(r):
            return (m - q) * q + 2 * np.minimum(r, holes)

        Y = [(list(map(int, n[1:].split("_"))), v) for n, v in p.items() if n.startswith("Y")]
        band = item.get("band", 0)
        offA = self.offrows[:, 2]
        idle_contact = rate * supply(20)
        idle_contact -= p.get("one", 0) * (b == 21)
        for (x, y), v in Y:
            idle_contact += v * (
                (m - q) * q
                + 2 * np.minimum(band, holes)
                + 2 * offA * np.maximum(0, m - q + b - offA - y)
            )
        idle_contact -= p.get("n21", 0) * (b == 21)
        off = (self.I[:, :12] @ pv + idle_contact + pv[7] * self.G + pv[8] * self.H).max(1)
        m, b, a, q = self.indexed.T
        paths = 2 * (21 * b - 9 * a + m - q)
        links = rate * paths
        base = self.A[:, :12] @ pv - 2 * pv[4] * self.marked
        supply = rate * (m - q) * q
        u = m - q + b - a
        for (x, y), v in Y:
            supply += v * (
                (m - q) * q
                + 2 * a * np.maximum(0, u - x)
                - 2 * np.maximum(0, N - band - u - x * a - y * (b - a))
            )
        supply += (p.get("lower", 0) - p.get("upper", 0)) * (q - 8)
        sel = slice(self.first, self.final)
        st, pre = self.stay, self.first
        survivor = base[st] + price - pv[5] * self.loss + supply[st]
        bonus = pv[11] + links[st]
        remaining = b[st] - self.loss
        deleted = base[sel] + supply[pre:]
        last = base[self.final :] + supply[pre:] + links[pre:]
        last += p.get("one", 0) * (21 * b - 9 * a)[pre:]
        ok = np.ones(len(q), dtype=bool)
        if special:
            s0, k0, H0, ma, E, bot, top, lo = item["case"]
            ok = (q <= ma) & (21 * b - 9 * a >= bot)
            # The Lean filter uses only the largest eligible p. Verify
            # that this gives the identical set of rows at all cited cutoffs.
            largest = np.minimum(np.where(q < 9, 3, 4), 20 + q + a - s0)
            single = ok.copy()
            for j in range(5):
                d = m + b
                z = np.array(
                    [40 * (172 - i + j) - 4 * pure_floor(20, 172 - i + j) for i in range(22)]
                )[d]
                cost = 6 * s0 + 16 + 8 * k0 + 2 + 2 * a - 2 * ((q - j) ** 2 // 4)
                D = np.maximum(0, 2 * (173 - s0 - d + q + a) - 26 * j - BILL[d, b])
                ok &= ~((q >= [0, 1, 3, 6, 9][j]) & (s0 - 1 - q - a + j <= 19) & (cost + D > z))
                single &= ~((largest == j) & (cost + D > z))
            assert np.array_equal(single, ok)
        height = self.unit * self.e + self.B
        late = np.zeros(len(deleted), dtype=int)
        K = 3 * pv[6] + pv[9] + pv[10]
        J = pv[10]
        margin, entries = [], []
        for h in reversed(levels):
            u, v = p.get("a" + str(h), 0), p.get("t" + str(h), 0)
            K += u + v
            if u + v:

                def cap(x, B):
                    bound = (h - B) // self.unit
                    return np.maximum(0, np.minimum(q[x] - 8, bound))

                survivor += u * cap(st, remaining) + v * cap(st, b[st])
                add = u * cap(sel, self.B) + v * cap(sel, b[sel])
                last += add
                deleted += np.where(height > h, 8 * u + (8 + a[pre:]) * v, add)
                late += (height <= h) * (u + v)
            if special and h != H0:
                continue
            staymax = (survivor + bonus * (remaining <= h))[ok[st]].max(initial=-9000000000)
            charge = np.minimum(self.e, 8) * late + np.minimum(self.e * late, counter)
            premax = (deleted - charge)[(height >= h) & ok[sel]].max(initial=-9000000000)
            lastmax = last[(height == h) & ok[sel]].max(initial=-9_000_000_000)
            gap = s - 20 - k
            target = (
                K * (16 + 8 * k)
                - J * (13 * (gap // 11) + 5 * (gap // 19))
                + 19 * pv[11]
                + 40 * rate * (self.order - s)
                - counter * (gap // 11)
            )
            target -= sum(v for _, v in Y) * 2 * N * np.maximum(0, s - band)
            if special:
                target += p.get("lower", 0) * lo - p.get("upper", 0) * E - p.get("n21", 0) * top
            upper = (
                (s - k - 1) * (staymax + 2 * shift[k])
                + k * premax
                + lastmax
                + (self.order - s) * (off[s] + 2 * idle[k])
            )
            margin.append(target - upper)
            entries.append([staymax, premax, lastmax, K, J])
        fields = np.array(entries[::-1]).T
        fields[:3] -= 4 * (179 - self.order) * pv[6]
        data = dict(
            zip(
                "stay pre last K J off idle shift".split(),
                fields.tolist() + [x.tolist() for x in (off, idle, shift)],
            )
        )
        return {**item, **data}, np.stack(margin[::-1])


def select(unit):
    g = Grid(unit)
    prices = json.loads((ROOT / f"prices173_{unit}.json").read_text())
    data, scores = zip(*(g.certificate(d) for d in prices))
    data = list(data)
    scores = np.stack(scores)
    peaks = len(g.peaks)
    eligible = g.s >= 44 if unit == 2 else g.s <= 43
    best = scores.max(0)
    bad = {
        (int(g.s[j]), int(g.k[j]), int(i + unit)) for i, j in np.argwhere((best <= 0) & eligible)
    }
    print(
        unit,
        "direct",
        int((eligible & (best > 0)).sum()),
        "minimum",
        int(best[(best > 0) & eligible].min()),
        "remaining",
        len(bad),
        flush=True,
    )
    assert len(bad) == 0 if unit == 2 else len(bad) == 140
    masks = np.sum((scores > 0) * (1 << np.arange(peaks))[None, :, None], axis=1).T.tolist()
    for d in data:
        d.update(S=set(), Kset=set(), M=set())
    paths = {}
    for j, (s, k) in enumerate(g.cells):
        if not eligible[j]:
            continue
        rem = sum(1 << i for i in range(peaks) if (s, k, i + unit) not in bad)
        path = []
        while rem:

            def rank(n):
                return (masks[j][n] & rem).bit_count(), (s in data[n]["S"]) + (k in data[n]["Kset"])

            take = max(range(len(data)), key=rank)
            hits = masks[j][take] & rem
            assert hits
            rem -= hits
            d = data[take]
            d["S"].add(s)
            d["Kset"].add(k)
            d["M"].update(i for i in range(peaks) if hits >> i & 1)
            path.append(take)
        paths[s, k] = [path, []]
    assert all(d["S"] for d in data)
    if unit == 3:
        g = Grid(3, True)
        cases = json.loads((ROOT / "regions173.json").read_text())
        assert len(cases) == len(bad) and {tuple(c) for c, ds in cases} == bad
        for (s, k, h), ds in sorted(cases):
            ids = []
            for item in ds:
                assert item["case"][:3] == [s, k, h]
                t, score = g.certificate(item)
                gap = int(score[0, g.cells.index((s, k))])
                assert gap == item["min"] and gap > 0
                i = h - unit
                t.update(S=[s], Kset=[k], M=[i])
                for key in "stay pre last K J".split():
                    t[key] = [0] * i + t[key] + [0] * (peaks - 1 - i)
                ids.append(len(data))
                data.append(t)
            paths[s, k][1].append((h - unit, ids))
    print(
        unit,
        len(data),
        "tables",
        sum(len(d["lines"]) for d in data),
        "lines",
        sum(len(v[0]) for v in paths.values()),
        "selections",
    )
    assert (
        len(data),
        sum(len(d["lines"]) for d in data),
        sum(len(v[0]) for v in paths.values()),
    ) == ((234, 3162, 20456) if unit == 2 else (303, 3352, 709))
    assert best[(best > 0) & eligible].min() == (891 if unit == 2 else 299)
    return data, paths


def lean_table(i, data, unit):
    p = data["p"]
    slices = []
    for r in range(unit + 1, 13 * unit + 2):
        v = [0, 0, p.get("a" + str(r - 1), 0), p.get("t" + str(r - 1), 0)]
        if any(v):
            slices.append("⟨" + ",".join(map(str, [r] + v)) + "⟩")
    names = "u v inactive Z paid F G H root energy reserve".split()
    base = ",".join(str(p.get(k, 0)) for k in names)
    bid = f'⟨⟨{base}, [{", ".join(slices)}]⟩,0⟩'
    lines = [f"⟨{m},{b}⟩" for m, b in data["lines"]]
    direction = f'⟨{bid},{data["pen"]},{lines[0]},[{", ".join(lines[1:])}]⟩'

    direction = f'⟨{direction},{p.get("bare", 0)},{p.get("reach", 0)},{p.get("C", 0)}⟩'

    terms = []
    for key, v in p.items():
        if key.startswith("Y"):
            a, b = map(int, key[1:].split("_"))
            terms.append(f'⟨{v},⟨{data["band"]},{a},{b}⟩⟩')
    aux = ",".join(str(p.get(k, 0)) for k in ("one", "n21", "lower", "upper"))
    region = [0, 0, 21, 0, 173, 0, 4096]
    fine = "false"
    if "case" in data:
        s, k, h, q, hi, bot, top, lo = data["case"]
        region = [s, k, q, bot, top, lo, hi]
        fine = "true"
    zone = ",".join(map(str, region))
    direction = f'⟨{direction},[{",".join(terms)}],{aux},{fine},⟨{zone}⟩⟩'

    def pack(name):
        needed = data[{"idle": "Kset", "off": "S", "shift": "Kset"}.get(name, "M")]
        values = [x if j in needed else 0 for j, x in enumerate(data[name])]
        assert max(map(abs, values)) <= 10**10, (name, i, min(values), max(values))
        return hex(sum((10**10 + x) << (48 * j) for j, x in enumerate(values)))

    masks = [
        hex(sum(1 << (step * j) for j in data[key]))
        for step, key in [(1, "S"), (1, "Kset"), (48, "M")]
    ]
    fields = [direction] + masks + [pack(k) for k in "stay pre last K J off idle shift".split()]
    return f"def table{i} : Table :=\n  ⟨" + ",\n   ".join(fields) + "⟩\n"


def render(dst, unit, data, paths):
    name = "Duo" if unit == 2 else "Trio"
    scope = "Erdos151.Cap21.Nested." + name
    head = (
        f"\nnamespace {scope}\nopen Erdos151.PriceCheck\n"
        "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n"
    )
    column_head = head.replace("Erdos151.PriceCheck", "Erdos151.Cap21.Replay")

    def write(module, text):
        (dst / (name + module + ".lean")).write_text(text + f"\nend {scope}\n")

    def tree(left, right):
        if left == right:
            return f"table{left}"
        mid = (left + right) // 2
        return f"(if j ≤ {mid} then {tree(left,mid)} else {tree(mid+1,right)})"

    tables = "\n".join(lean_table(i, d, unit) for i, d in enumerate(data))
    write(
        "Tables173",
        f"import {name}Table173\n"
        + column_head
        + tables
        + "\ndef choose (j : ℕ) : Table := "
        + tree(0, len(data) - 1)
        + "\n",
    )
    batches = []
    i = 0
    while i < len(data):
        ids = []
        s = data[i].get("case", [0])[0]
        while i < len(data) and s == data[i].get("case", [0])[0] and len(ids) < (8 if s else 4):
            ids.append(i)
            i += 1
        permit = "simple" if not s else "use" + str(s)
        body = f"import {name}Tables173\nimport Inputs179\n"
        if s:
            body += f"import NestedColbound{s}\n"
        body += column_head
        if s:
            body += f"""private def {permit} : Permit := fun j =>
  if h : j = {s} then Packed.bound{s}.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

"""
        for k in ids:
            body += f"""theorem valid{k} : table{k}.Valid inputs {permit} := by
  constructor <;> decide +kernel
#print axioms valid{k}

"""
        write(f"Batch173_{len(batches)}", body)
        batches.append(ids)
    print(name, len(batches))
    lo, hi = (44, 173) if unit == 2 else (20, 43)
    starts = list(range(lo, hi + 1, 8 if unit == 2 else 2))
    for j, start in enumerate(starts):
        body = f"import {name}Tables173\nimport {name}Selector173\n" + head
        for s in range(start, min(hi + 1, start + (8 if unit == 2 else 2))):
            items = [str((ids, extra)) for ids, extra in (paths[s, k] for k in range(s - 19))]
            body += f"""private def tests{s} : List Plan := [{','.join(items)}]
theorem support{s} : Certified choose → ∀ k, 20+k ≤ {s} → Row {s} k := by
  have ok : bandCheck choose {s} 0 tests{s} := by decide +kernel
  have sz : tests{s}.length = {s-19} := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support{s}

"""
        write(f"Band173_{j}", body)

    body = "".join(f"import {name}Batch173_{j}\n" for j in range(len(batches)))
    body += f"import {name}Selector173\n" + head
    body += """private theorem bothValid (P : Prop) [Decidable P] {a b : Table}
    (ha : ∃ d p, a.Valid d p) (hb : ∃ d p, b.Valid d p) :
    ∃ d p, (if P then a else b).Valid d p := by
  split <;> assumption

theorem certified : Certified choose := by
  intro j
  unfold choose
"""

    def proof(l, r, indent):
        if l == r:
            return indent + f"exact ⟨_,_,valid{l}⟩\n"
        mid = (l + r) // 2
        return (
            indent
            + f"refine bothValid (j ≤ {mid}) ?_ ?_\n"
            + indent
            + "·\n"
            + proof(l, mid, indent + "  ")
            + indent
            + "·\n"
            + proof(mid + 1, r, indent + "  ")
        )

    write("Certified173", body + proof(0, len(data) - 1, "  ") + "#print axioms certified\n")
    body = "".join(f"import {name}Band173_{j}\n" for j in range(len(starts)))
    body += f"import {name}Certified173\n" + head
    claim = "Certified choose → ∀ k, 20+k ≤ s → Row s k"
    body += f"private theorem allRowsValid : ∀ s, {lo} ≤ s → s ≤ {hi} → {claim} := by\n"
    for s in range(lo, hi + 1):
        body += (
            f"  refine closedNext (P := (fun s => {claim})) (l := {s}) (u := {hi}) support{s} ?_\n"
        )
    body += "  intro s lo hi\n  omega\n\ntheorem covered173 : Covered := by\n"
    body += (
        "  intro s k hk hs lo\n  exact allRowsValid s lo hs certified k hk\n"
        if unit == 2
        else "  intro s k hk hs\n  exact allRowsValid s (by omega) hs certified k hk\n"
    )
    write("All173", body + "#print axioms covered173\n")


def baseline():
    g = down174.Grid(173)
    previous = json.loads((ROOT / "prices174.json").read_text())
    assert len(previous) == 105
    best = np.maximum.reduce([g.certificate(item)[1] for item in previous])
    assert best.size == 298375 and (best <= 0).sum() == 25408 and best.min() == -52617914
    print("105 directions replayed, 25408 residual cells out of 298375.", flush=True)


def axes():
    act = [
        (m, b, a, q, B)
        for t, m, b, a, q in types(21)
        if t
        for e in range(q - 7)
        for B in range(b - a, b + 1)
    ]
    off = [(m, b, a, q) for t, m, b, a, q in types(21) if not t]
    for j in range(3):
        yield "now" + str(j), f"(({j}:ℤ)-1-y.2.2)/3", [(j - 1 - B) // 3 for m, b, a, q, B in act]
        yield "start" + str(j), f"(({j}:ℤ)-1-y.1.b)/3", [(j - 1 - b) // 3 for m, b, a, q, B in act]
    yield "onroom", "21*y.1.h+12*y.1.a : ℕ", [21 * b - 9 * a for m, b, a, q, B in act]
    yield "onH", "y.1.h", [b - a for m, b, a, q, B in act]
    yield "off21", "if y.1.b = 21 then 1 else 0", [int(b == 21) for m, b, a, q in off]
    yield "offholes", "(3+(21-y.1.d)).choose 3 - 1 : ℕ", [
        (24 - m - b) * (23 - m - b) * (22 - m - b) // 6 - 1 for m, b, a, q in off
    ]
    for t in (12, 16, 18, 19, 20):
        yield "offX" + str(t), f"let x := y.1; x.r*x.q + x.a*(2*(x.h+x.r-{t})) : ℕ", [
            (m - q) * q + 2 * a * max(0, b - a + m - q - t) for m, b, a, q in off
        ]
    for t in (0, 4, 6, 8, 10, 12):
        yield "onX" + str(t), f"let x := y.1; x.r*x.q + x.a*(2*(x.h+x.r-{t})) : ℕ", [
            (m - q) * q + 2 * a * max(0, b - a + m - q - t) for m, b, a, q, B in act
        ]


def emit(dst, key, fn, xs, imports="import Blocks179"):
    text = imports + """
namespace Erdos151.Cap21.Nested.Packed
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word
set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""
    if fn.endswith(": ℕ"):
        fn = "((" + fn + ") : ℤ)"
    boundaries = [0, 6969, 13734, 20118, 27132]
    r = max(map(abs, xs))
    if len(xs) == 12188:
        text += f"def {key} := column false (fun y => {fn}) {r} {word(xs,r)} (by decide) (by decide +kernel)\n"
    else:
        assert len(xs) == 27132
        for i, (lo, hi) in enumerate(zip(boundaries, boundaries[1:])):
            text += f"private def {key}{i} := part (fun y => {fn}) {r} z{i} {word(xs[lo:hi],r)} (by decide +kernel)\n"
        text += f"def {key} := liveColumn {key}0 {key}1 {key}2 {key}3 (by decide)\n"
    name = "NestedCol" + key
    (dst / (name + ".lean")).write_text(text + "\nend Erdos151.Cap21.Nested.Packed\n")


def columns(dst):
    for arg in axes():
        emit(dst, *arg)
    for s in range(25, 36):
        xs = []
        for t, z, b, a, q in types(21):
            if not t:
                continue
            d = z + b

            def cost(p):
                return (
                    40 * (172 - d + p)
                    - 4 * pure_floor(20, 172 - d + p)
                    - 6 * s
                    - 2
                    - 2 * a
                    + 2 * ((q - p) ** 2 // 4)
                    - max(0, 2 * (173 - s - d + q + a) - 26 * p - bill(21, d, b))
                )

            p = min(3 if q < 9 else 4, 20 + q + a - s)
            v = cost(p) if p >= 0 else 4096
            xs.extend([v] * ((q - 7) * (a + 1)))
        emit(
            dst, "bound" + str(s), f"localLimit {s} y.1", xs, "import Blocks179\nimport NestedLimit"
        )


def ceiling(s, d, q, p):
    m = 172 - d + p
    return (
        40 * m
        - 4 * pure_floor(20, m)
        - 6 * s
        - 2
        + 2 * ((q - p) ** 2 // 4)
        - max(0, 2 * (173 - s - d + q) - 26 * p - bill(21, d, 0))
    )


def exhaustive():
    # Use the same maximum q,d and the same (even) marked excess
    # throughout each test. Here u is the count of fully bare idle vertices.
    cases = json.loads((ROOT / "regions173.json").read_text())
    assert sum(not ds for _, ds in cases) == 63
    assert sum(len(ds) > 1 for _, ds in cases) == 14
    bands = [(0, 63), (64, 84), (85, 105), (106, 126), (127, 147), (148, 173)]

    def box(q, lo, hi, a, b):
        return any(
            ma >= q and bot <= a and b <= top and low <= lo and hi <= up
            for item in ds
            for _, _, _, ma, up, bot, top, low in [item["case"]]
        )

    def strip(q, lo, hi):
        hi = 2 * (hi // 2)
        return hi < lo or box(q, lo, hi, 0, 173) or all(box(q, lo, hi, a, b) for a, b in bands)

    for (s, k, h), ds in cases:
        for q in range(9, 22):
            for d in range(q, 22):
                low = 16 + 8 * k
                high = min(
                    [s * (q - 8)]
                    + [
                        ceiling(s, d, q, p)
                        for p in range(6)
                        if s + p <= 20 + q and (p < 5 or q >= 14)
                    ]
                )
                p = 21 + q - s
                if 1 <= p <= 3:
                    assert strip(q, low, min(high, ceiling(s, d, q, p)))
                    if 8 * q <= (20 - p) * (q - 8):
                        assert strip(q, max(low, 176 + 2 * q + 16 * (q - p) + 16 - 8 * s), high)
                else:
                    assert strip(q, low, high)
    print("140 exceptional cells. 63 empty, 63 single-price and 14 split cells.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "output", type=Path, nargs="?", help="also regenerate all nested proof modules"
    )
    dst = parser.parse_args().output
    assert min(Z(21, 173, i) for i in range(22)) == 1
    baseline()
    exhaustive()
    if dst:
        dst.mkdir(exist_ok=True)
        nested173.render(dst)
        columns(dst)
    for unit in (2, 3):
        data, paths = select(unit)
        if dst:
            render(dst, unit, data, paths)
    print("All 301975 cells at 173 pass. Strict comparison minimum 1.")
