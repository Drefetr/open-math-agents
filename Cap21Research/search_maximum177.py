"""Exact bare crossing maxima at order 177.

Read the attained values and weighted hosts from Lean. Reconstruct all
53 integer prices, including their three packed lookup tables and line
bounds, then test both sides of every integer cut. No solver is needed.
"""
import csv
import io
import json
from collections import Counter
from pathlib import Path
import re

import numpy as np

from live177 import archived
from paired_search import ROLES
from search177 import PairedDomain
from search_bare177 import crossing
from search_eight177 import (FLAGS, GRID, ROOTS, SOURCE, domain, extend, lean, light,
                             mass, matrix, minimum, pack, read_blocks, support, validate)
from search_positive177 import DRY

HERE = Path(__file__).parent
CUTS = HERE / "maximum_cuts177.json"
TABLE = HERE / "maximum177.csv"


def records():
    for k in range(1, 120):
        module = f"MaxBlock{(k+2)//3:02d}_177"
        text = (SOURCE/f"{module}.lean").read_text()
        desc = text.split(f"def point{k} : Point := ", 1)[1].splitlines()[0]
        m = re.fullmatch(r"⟨⟨(true|false),(true|false)⟩,⟨(\d+),(\d+)⟩,(\d+)⟩", desc)
        u, v, i, j, bound = m.groups()
        code = "".join(str(int(t == "true")) for t in (u, v))
        proof = text.split(f"theorem attained{k} :", 1)[1].split("#print", 1)[0]
        key = f"M{k:03d}_177"
        assert f"(L:={key}Hosts) (U:={key}Entries)" in proof
        h, a, den = map(int, re.search(r"\(h:=(\d+)\) \(a:=(\d+)\) \(D:=(\d+)\)", proof).groups())
        yield code, (int(i), int(j)), int(bound), h, a, den, archived(module, key)


def csv_text(found):
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers", "max_X",
                     "witness_H", "witness_A", "denominator", "Lean_point"])
    for (code, pair), record in sorted(found.items()):
        writer.writerow([*code, *pair, *record])
    return out.getvalue()


def assignments(data, blocks):
    zeros = {}
    previous = set()
    for code, h, pairs, den, rows in read_blocks():
        for pair in pairs:
            key = code, pair
            previous.add(key)
            if key in DRY and key not in zeros:
                assert crossing(rows) == 0
                zeros[key] = 0, h, 38-h, den, "bareProfile177"
    assert len(previous) == 122 and set(zeros) == DRY
    found = zeros.copy()
    for code in FLAGS:
        A, T, eq, _, roles, hosts, tags = extend(data, True, code)[0]
        lookup = {(ROLES[r], *d, *u): i for i, (r, d, u) in enumerate(zip(roles, hosts, tags))}
        assert len(lookup) == len(roles)
        for k, (flag, p, x, h, a, den, rows) in enumerate(blocks, 1):
            if flag != code:
                continue
            assert (code, p) not in found and den > 0 and x > 0
            assert 0 < p[0] <= a and minimum(code, p) <= h and h+a <= 58
            assert crossing(rows) == x*den and support(rows)[0] == h*den
            assert light(rows) == a*den and mass(rows)[ROOTS[code[1]]] >= den
            ids = []
            for num, role, d, u in rows:
                assert num > 0
                key = (role, *d, *u)
                if key not in lookup:
                    key = (role, *d[:6], d[7], d[6], *u)
                ids.append(lookup[key])
            # Exact products even for witnesses with very large denominators.
            sums = A[:, ids].astype(object) @ np.array([n for n, *_ in rows], dtype=object)
            assert int(sums[136]) == den*(a+h)
            target = T[GRID.index(p)].astype(object)*den
            assert (sums >= target).all() and (sums[eq] == target[eq]).all()
            validate(rows, den, p, code, True)
            found[code, p] = x, h, a, den, f"point{k}"
        del A, lookup
    assert set(found) == previous
    assert csv_text(found) == TABLE.read_text()
    assert {v[0] for v in found.values()} == set(range(36))
    assert [k for k, v in found.items() if v[0] == 35] == [("01", (2, 2))]
    print("177 maximum X, 122 branches, range 0..35, unique maximum 01 (2,2)")
    print("Attaining H+A counts", sorted(Counter(v[1]+v[2] for v in found.values()).items()))


def paid_price(w):
    """Restore the reserved slack shares before constructing the bid."""
    return (w[149]+10*(w[140]+w[298])+18*w[311]+17*w[327]
            +sum(w[i] for i in (45, 25, 27, 70, 72, 134))+2*(w[124]+w[125]))


def price(w, top, lo, hi, credit, grid):
    slices = []
    for j in range(157, 289, 4):
        c, cs, t, ts = w[j:j+4]
        if any((c, cs, t, ts)):
            slices.append(((j-157)//4-19, c, t, cs, ts))
    paid = paid_price(w)
    summit = int(np.argmax(grid.deficiency[35]*w[148]-(paid+w[147])*np.arange(22)))
    bid = (*w[145:149], paid, *w[151:157], slices)
    return (bid, w[150], w[289], w[290], w[293], w[297], w[298], w[311], w[327], w[140],
            w[45], w[25], w[27], w[70], w[72], w[124], w[125], w[134], w[357], w[381],
            w[405], w[404], w[136], w[406], (*top, 0, 0), lo, hi, credit, summit)


def costs(w, grid):
    """Reconstruct the 43 line bounds and 560 (q, r, b) bounds per plan."""
    rate = w[136]
    paid = paid_price(w)
    line = [int(x)*w[148]-paid*i for i, x in enumerate(grid.deficiency[35])]
    best = [max(line[i]+line[t-i] for i in range(max(0, t-21), min(t, 21)+1)) for t in range(43)]

    def reward(q, g, v, j, e):
        sel = not v and g <= 8
        outer = not v and (g <= 8 or g > q-4)
        bound = g+j-8*v-e
        light = not v and q == 8
        light_ext = not v and (q == 8 or g > q-4)
        return (w[289]*v+w[297]*(2*v+e)-w[290]*j-2*w[149]*max(0, 7-g)
                + w[293]*(v+j*(e==2))
                + 2*w[298]*(9*g-66 if light else bound)
                + 2*w[311]*(5*(g-8) if light else 13*bound)
                + 2*w[327]*(min(12*(q-8)-5*(q-g), 12*g) if not v else 12*bound)
                + 2*w[140]*(9*g-66 if sel else bound)+2*w[45]*(q-8 if sel else bound)
                + 2*(w[25]+w[27])*(g-8 if light else 0)
                + 2*(w[70]+w[72])*(g-8 if sel else 0)
                + 2*(w[124]+w[125])*(g-8 if sel else bound)
                + 2*w[134]*(min(g, q-8) if sel else bound)
                + w[357]*(2*q-g-8 if light_ext else bound)
                + w[381]*(2*q-g-8 if outer else bound)
                + w[404]*(sel-light)+rate*sel)

    def scores(q, r, b):
        for g in range(q+1):
            val = best[r+2*b+g]
            yield val+reward(q, g, 0, 0, 0)
            for j in range(2):
                for e in range(3):
                    if 8+e <= g+j <= q and 3*e+2*b <= 6:
                        yield val+reward(q, g, 1, j, e)

    values = []
    for q in range(8, 22):
        for r in range(22-q):
            for b in range(22-q-r):
                assert len(values) == 560-(22-q)*(23-q)*(24-q)//6+r*(45-2*q-r)//2+b
                values.append(max(scores(q, r, b)))
    return pack(best), pack(values)


def trajectory(w):
    """Parts depending on (q,h) and (q,b) in the undeleted host cost."""
    left, right = [], []
    for q in range(8, 22):
        e = q-8
        for b in range(22-q):
            assert len(left) == 105-(22-q)*(23-q)//2+b
            lhs = rhs = 0
            for j in range(157, 289, 4):
                r = (j-157)//4-19
                lhs += (w[j]+w[j+1])*max(0, min(e, (r-1+2*(13-b))//3))
                rhs += (w[j+2]+w[j+3])*(e-min(max(0, (3*e+2*b-26-r+3)//3), e))
            left.append(lhs)
            right.append(rhs)
    return pack(left), pack(right)


def affine(w, top, lo, hi, c, t):
    """At (0,0) the matrix assumes H >= 1. Price H separately instead."""
    constant = sum(int(v)*a for v, a in zip(t, w)) - w[404] + c - sum(a*b for a, b in zip(top, (58, 35, 1, 83)))
    light = -24*w[25]-26*w[27]+10*w[134]+8*w[357]
    broad = 10*w[45]-24*w[70]-26*w[72]-8*w[124]-10*w[125]+8*w[381]
    return (lo, hi, 'true' if w[405] else 'false', constant, light, broad, w[404], w[136], w[406])


def plans(data):
    """Recompute every column maximum and every number in the compact prices.

    The two exact survivor coordinates replace the lower-bound prices on
    H and H+A. The ceiling is enforced directly. Use its vacated slot 406
    for the bare loss, equal to X after summation.
    """
    score, first = domain(data)
    grid = PairedDomain(21, 177)
    A, T, eq, n, roles, _, tags = extend(data, True, "11")[0]
    assert np.array_equal(A[135]+A[404], A[136])
    A[406] = tags[:, 0]
    assert n == 140 and (T[:, n+1:n+5] == [58, 35, 1, 83]).all()
    assert (T[:,404] == 1).all() and (T[:,405] == 1).all()
    assert (T[:,406] == 0).all() and tuple(GRID[0]) == (0,0)
    cuts = json.loads(CUTS.read_text())
    assert len(cuts) == 53
    allowed = {25,27,45,70,72,124,125,134,136,140,289,290,293,297,298,
               311,327,357,381,404,405,406} | set(range(145, 289))
    for k, (lo, hi, raw) in enumerate(cuts):
        assert -20 <= lo <= hi <= 13
        assert sorted(set(i for i, _ in raw)) == [i for i, _ in raw]
        assert all(type(i) is int and type(v) is int and i in allowed and
                   (v > 0 or eq[i] or i in (136,404)) for i, v in raw)
        weights = dict(raw)
        w = [weights.get(i, 0) for i in range(len(A))]
        assert w[406] > 0 and w[296] == 0  # Independent of sharpness.
        ix = np.flatnonzero(w)
        block = A[ix]
        assert max(-int(block.min()), int(block.max()))*sum(map(abs, w)) < 2**63
        val = np.array(w, dtype=np.int64)[ix] @ block
        top = [int(val[(roles == i) & (score <= hi)].max()) for i in range(3)]
        top.append(int(val[roles == 3].max()))
        credit = top[1]-int(val[first & (score >= lo) & (score <= hi)].max())
        assert credit >= 0
        plan = price(w, top, lo, hi, credit, grid)
        assert f'def p{k} : Plan := '+lean(plan) in (SOURCE/"MaxPlan.lean").read_text()
        a, b = costs(w, grid)
        assert f'def c{k} : Caps := ⟨p{k},\n  {a},\n  {b}⟩' in (SOURCE/"MaxCaps.lean").read_text()
        ltab, rtab = trajectory(w)
        assert f'def t{k} : Fast := ⟨c{k},\n  {ltab},\n  {rtab}⟩' in (
            SOURCE/f"MaxStay{k}_0.lean").read_text()
        r = affine(w, top, lo, hi, credit, T[0])
        assert f'def r{k} : Affine := '+lean(r) in (SOURCE/"MaxRates.lean").read_text()
        yield r, w, T, credit-sum(v*c for v, c in zip(top, (58, 35, 1, 83)))


def upper(data, blocks):
    """Check the exact Lean schedule, including its unbounded upper side."""
    rates = list(plans(data))
    text = (SOURCE/"MaxRegions.lean").read_text()
    cases = text.split('def cases177 : List (Point × List Step) := [\n')[1].split(']\n\n')[0].splitlines()
    assert len(cases) == len(blocks) == 119
    gaps = []
    used = set()
    for line, (code, p, x, *_) in zip(cases, blocks):
        steps = [tuple(map(int, t)) for t in re.findall(r'⟨(\d+),(\d+),(\d+)⟩', line)]
        flags = tuple("true" if bit == "1" else "false" for bit in code)
        assert line.strip().removesuffix(',') == lean(((flags, p, x), steps))

        def gap(k, s, right):
            r, w, T, delta = rates[k]
            lo, hi, high, constant, u, v, fringe, rate, fee = r
            if not lo <= z <= hi or (high == "true" and code[1] == "0"):
                return None
            if (fringe < 0 and code[0] == "1") or (right and rate < 0):
                return None
            # Minimum over all integral sizes on the chosen side.
            size = s+1 if right else s if rate < 0 else 0
            h = minimum(code, p)
            target = list(map(int, T[GRID.index(p)]))
            target[136], target[404], target[405], target[406] = size, h, int(code[1]), x+1
            direct = sum(t*a for t, a in zip(target, w)) + delta
            assert direct == constant+u*p[0]+v*p[1]+fringe*h+rate*size+fee*(x+1)
            return direct

        for z in range(-20, 14 if code[1] == "1" else 12):
            for l, r, s in steps:
                a, b = gap(l, s, False), gap(r, s, True)
                if a is not None and b is not None and min(a, b) > 0:
                    gaps.append(min(a, b))
                    used.update((l, r))
                    break
            else:
                raise AssertionError((code, p, z))
    assert len(used) == 53 and len(gaps) == 3930 and min(gaps) == 41634
    print("Full-domain upper bounds", len(used), "prices,", len(gaps),
          "first-score cases, minimum scaled gap", min(gaps))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    data = matrix()
    blocks = list(records())
    assignments(data, blocks)
    upper(data, blocks)


if __name__ == "__main__":
    main()
