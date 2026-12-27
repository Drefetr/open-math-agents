"""Integral degree-eight and broad-only nonlive counts at (94,35,-20).

Replay the assignments, the small repair and four separating inequalities.
The exact replay and Lean proofs are independent of the optional LP search.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import re

import numpy as np

from live177 import archived
from paired_search import ROLES
from search177 import PairedDomain
from search_first177 import ROOTS, domain, initial_pool, mass, price_search
from search_fork177 import FLAGS, extend, margins, matrix, support, validate
from search_fringe177 import (GRID, SOURCE, branches, fit_block, minimum,
                              read_blocks as previous, render)
from search_shared177 import passed

CUTS = Path(__file__).with_name("eight_cuts177.json")
EXCLUDED = (4, 10)
HISTOGRAM = [20, 38, 16, 14, 12, 10, 7, 4, 1]


def light(rows):
    return sum(n for n, role, d, u in rows if role == "stay" and d[3] == 8 and u[1] == 0)


def repair():
    old = archived("FringeRepair177", "Swap177", hosts_from=("FirstSmall177", "FirstLive177"))
    new = archived("EightRepair177", "Whole177")
    assert light(old) == 2365 and light(new) == 37*64
    assert support(old) == support(new) == (64, 0, 0)
    assert mass(old) == mass(new) == {ROOTS["0"]: 64}

    def histogram(rows, i):
        hist = Counter()
        for n, role, d, _ in rows:
            if role == "stay":
                hist[d[i]] += n
        return hist

    def fixed(rows):
        return [(n, r, d, u) for n, r, d, u in rows if u[1] or r in ("idle", "last")]

    assert fixed(new) == fixed(old)
    for i in (6, 7):
        assert histogram(new, i) == histogram(old, i)
    for rows in (old, new):
        points = {p for p in passed(rows, 64, GRID) if all(min(t) >= 0 for t in margins(rows, 64, p))}
        assert points == {(2, 2), (2, 3), (3, 3), (3, 4), (4, 4)}
        for p in points:
            validate(rows, 64, p, "10", True)
    print("Swap177 rejected at A = 2365/64. Whole177 has A = 37 and H = 1 on all five pairs.")


def read_blocks():
    for idx in range(1, 35):
        module = f"EightBlock{(idx+2)//3:02d}_177"
        text = (SOURCE / f"{module}.lean").read_text()
        key = f"E{idx:02d}_177"
        rows = archived(module, key)
        desc = text.split(f"def eightBlock{idx:02d} : Block := ", 1)[1].splitlines()[0]
        u, v, h, parts = re.fullmatch(r"⟨⟨(true|false),(true|false)⟩,(\d+),\[(.+)\]⟩", desc).groups()
        code = "".join(str(int(flag == "true")) for flag in (u, v))
        points = [tuple(map(int, pair)) for pair in re.findall(r"⟨(\d+),(\d+)⟩", parts)]
        den = int(re.search(rf" (\d+) {key}Hosts {key}Entries :=", text).group(1))
        yield code, int(h), points, den, rows


def replay(pack):
    score, first = domain(pack)
    blocks = list(read_blocks())
    for name, text in files(blocks):
        assert (SOURCE/name).read_text() == text
    seen, hist, union = [], Counter(), set()
    for code in FLAGS:
        A, T, eq, n, roles, data, labels = extend(pack, True, code)[0]
        # Row 137 is |broad| - |light| with target j-i. The signed support
        # row is +H for positive branches and -H for zero branches.
        indicator = A[-3] if code[0] == "1" else -A[-3]
        assert np.isin(indicator, (0, 1)).all() and (A[137] <= indicator).all()
        assert not eq[137] and T[:, 137].tolist() == [j-i for i, j in GRID]
        lookup = {(ROLES[r], *d, *u): i for i, (r, d, u) in enumerate(zip(roles, data, labels))}
        assert len(lookup) == len(roles)
        found = set()
        for flag, h, points, den, rows in blocks:
            if flag != code:
                continue
            root = ROOTS[code[1]]
            assert mass(rows)[root] >= den and support(rows)[0] == den*h
            assert light(rows) == den*(38-h)
            assert h <= 38 and bool(h) == (code[0] == "1")
            top = 3*(root[3]-8)+2*root[1]-26
            ids = []
            for num, role, d, u in rows:
                key = (role, *d, *u)
                if key not in lookup:
                    key = (role, *d[:6], d[7], d[6], *u)
                i = lookup[key]
                assert role == "idle" or score[i] <= top
                if role == "pre" and tuple(d[:4]) == root and d[4] == root[3]-8 and d[5] == root[1]:
                    assert first[i]
                ids.append(i)
            # Arbitrary-precision products. Check the exact H equality separately
            # from the old indicator bound. Each assignment works simultaneously
            # at all points listed in its Lean block.
            sums = A[:, ids].astype(object) @ np.array([n for n, *_ in rows], dtype=object)
            assert int(sums[-3]) == den*h and int(sums[136]) == den*38
            assert points
            for p in points:
                assert p not in found and h == minimum(code, p)
                target = T[GRID.index(p)].astype(object)*den
                assert (sums >= target).all() and (sums[eq] == target[eq]).all()
                validate(rows, den, p, code, True)
                hist[h] += 1
                found.add(p)
        assert found == set(branches(code)) - ({EXCLUDED} if code == "11" else set())
        seen.append(len(found))
        union.update(found)
        del lookup, A
    assert seen == [10, 10, 51, 51] and len(union) == 52
    assert hist == Counter(dict(enumerate(HISTOGRAM)))
    print("177 integral A and H, 34 assignments, 122/123 branches, 52 pairs, forks", seen)
    print("Minimum H from 0 to 8, branch counts", HISTOGRAM)


def files(rows):
    assert len(rows) == 34
    for i in range(0, len(rows), 3):
        head = """import EightProfiles

/-! A common assignment for each listed group of layer pairs.
    The two disjoint nonlive counts are both integral and sum to 38. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Fringe (Block)
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
        for num, record in enumerate(rows[i:i+3], i+1):
            code = render(num, record).replace(f'H{num:02d}_', f'E{num:02d}_')
            head += code.split("theorem block", 1)[0].replace("def block", "def eightBlock")
            k = f"{num:02d}"
            head += f"""theorem eightBlock{k}_data :
    eightChecks eightBlock{k} (38-eightBlock{k}.amount) {record[3]} E{k}_177Hosts E{k}_177Entries := by
  decide +kernel

theorem eightBlock{k}_ok : backs38 eightBlock{k} :=
  ⟨_,_,_,eightBlock{k}_data⟩

#print axioms eightBlock{k}_data

#print axioms eightBlock{k}_ok

"""
        yield f'EightBlock{i//3+1:02d}_177.lean', head+'end Erdos151.Cap21.Limit.LiveCell\n'


def pack(values):
    """Storage format of EightScreen.Caps.get, with signed 46-bit fields."""
    assert all(-2**45 <= x < 2**45 for x in values)
    return hex(sum((int(x)+2**45) << (46*i) for i, x in enumerate(values)))


def costs(w, k, grid):
    """Reconstruct the 43 line bounds and 560 (q,r,b) bounds per plan."""
    rate = w[136]*(-1 if k%2 == 0 else 1)
    paid = w[149]+10*w[140]+w.get(45, 0)
    line = [int(x)*w[148]-paid*i for i, x in enumerate(grid.deficiency[35])]
    best = [max(line[i]+line[t-i] for i in range(max(0, t-21), min(t, 21)+1)) for t in range(43)]

    def reward(q, g, v, j, e):
        sel = not v and g <= 8
        outer = not v and (g <= 8 or g > q-4)
        bound = g+j-8*v-e
        return (w[289]*v+w[297]*(2*v+e)-w[290]*j-2*w[149]*max(0, 7-g)
                + 2*w[140]*(9*g-66 if sel else bound)+2*w.get(45, 0)*(q-8 if sel else bound)
                + w.get(381, 0)*(2*q-g-8 if outer else bound)
                + w[137]*(sel-(not v and q == 8))+rate*sel)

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


def lean(x):
    if isinstance(x, list):
        return '['+','.join(map(lean, x))+']'
    if isinstance(x, tuple):
        return '⟨'+','.join(map(lean, x))+'⟩'
    return str(x)


def exclusion(data):
    """Evaluate the four plans directly on the uncompressed host matrix.
    Row 136 counts the union. Replace its old target 10 by a signed
    upper bound 38 or lower bound 39. For score 13 one pre row must be
    a full first deletion. Below 13 drop this restriction altogether.
    """
    A, T, eq, _, roles, _, _ = extend(data, True, "11")[0]
    score, first = domain(data)
    grid = PairedDomain(21, 177)
    plans = json.loads(CUTS.read_text())
    assert len(plans) == 4
    assert (A[135]+A[404] == A[136]).all() and np.isin(A[136], (0, 1)).all()
    gaps, limits = [], []
    for k, raw in enumerate(plans):
        z, size = 12+k//2, 38+k%2
        weights = dict(raw)
        assert len(weights) == len(raw) and weights[136] > 0
        assert all(0 <= i < len(A) for i in weights)
        assert all(eq[i] or v >= 0 for i, v in raw)
        w = [weights.get(i, 0) for i in range(len(A))]
        w[136] *= 1 if k%2 else -1
        assert not w[296]  # no sharp-mode term
        ix = np.flatnonzero(w)
        block = A[ix]
        # Bound every intermediate value of the dot product.
        assert max(-int(block.min()), int(block.max()))*sum(map(abs, w)) < 2**63
        values = np.array(w, dtype=np.int64)[ix] @ block
        target = list(map(int, T[GRID.index(EXCLUDED)]))
        assert target[136] == 10
        target[136] = size
        want = sum(t*v for t, v in zip(target, w))
        top = [int(values[(roles == i) & (score <= z)].max()) for i in range(3)]
        top.append(int(values[roles == 3].max()))
        credit = 0 if z == 12 else top[1]-int(values[first & (score == 13)].max())
        assert credit >= 0
        gaps.append(want-sum(v*n for v, n in zip(top, (58, 35, 1, 83)))+credit)
        # Lean proves the strict upper bound at one unit above the budget.
        limits.append(size + Fraction(1-gaps[-1], w[136]))
        # Check the direct and factored versions use the same plans.
        cuts = []
        for i in range(157, 289, 4):
            c, cs, t, ts = w[i:i+4]
            if any((c, cs, t, ts)):
                cuts.append(((i-157)//4-19, c, t, cs, ts))
        bid = (*w[145:149], w[149]+10*w[140]+w[45], *w[151:157], cuts)
        plan = (bid, w[150], w[289], w[290], w[297], w[140], w[45], w[137], w[381],
                w[405], w[136], (*top, 0, 0), z, credit, [16, 17, 17, 16][k])
        assert f'def p{k} : Plan := '+lean(plan) in (SOURCE/"EightPlan.lean").read_text()
        a, b = costs(weights, k, grid)
        assert f'def c{k} : Caps := ⟨p{k},\n  {a},\n  {b}⟩' in (SOURCE/"EightCaps.lean").read_text()
    assert gaps == [680400155, 1503069451, 178556665, 1215645811]
    assert limits[0] > limits[1]
    assert Fraction(457, 12) < limits[2] < limits[3] < Fraction(116, 3)
    for code, h, points, den, rows in previous():
        if code == "11" and EXCLUDED in points:
            assert limits[2] < h+Fraction(light(rows), den) < limits[3]
            break
    else:
        raise AssertionError("Missing earlier (4,10) assignment")
    print("At (4,10) with both flags positive the first score is 13 and 457/12 < A + H < 116/3.")
    print("Excluded (4,10), H and Z positive. Full-domain integer gaps", gaps)


def regenerate(data, folder):
    """Redo column generation for the 122 positive branches and the
    four plans. Compare the generated files with the checked sources.
    """
    score, first = domain(data)
    keep = initial_pool(data)
    old = {(r, *d[:6], sum(d[6:]), *u) for *_, rows in previous() for _, r, d, u in rows}
    keep |= np.array([(ROLES[r], *d[:6], sum(d[6:]), *u) in old for r, d, u in zip(*data[4:])])
    pool = keep.copy()
    out = []
    for code in FLAGS:
        A, T, eq, n, roles, d, u = extend(data, True, code)[0]
        light_row = (roles == 0) & (d[:, 3] == 8) & (u[:, 1] == 0)
        box = (np.vstack((A[:-3], light_row, A[-3:])),
               np.column_stack((T[:, :-3], np.zeros(len(T), int), T[:, -3:])),
               np.r_[eq[:-3], True, eq[-3:]], n, roles, d, u)
        del A
        for flag, h, points, _, _ in previous():
            if flag != code:
                continue
            points = [p for p in points if code != "11" or p != EXCLUDED]
            box[1][:, -4] = 38-h
            out.extend(fit_block(box, keep, score, first, code, h, points))
        del box
    folder.mkdir()
    for name, text in files(out):
        (folder/name).write_text(text)
        assert (folder/name).read_bytes() == (SOURCE/name).read_bytes(), name

    box = extend(data, True, "11")[0]
    A, T = box[:2]
    roles = box[4]
    plans = []
    for z in (12, 13):
        sc, ft = score.copy(), first
        if z == 12:
            ft = roles == 1
            sc[ft & (sc <= z)] = z
        for size, sign in ((38, -1), (39, 1)):
            A[136] *= sign
            T[:, 136] = sign*size
            plans.append(price_search(box, sc, ft, pool, EXCLUDED, z, z, [45, 136, 137, 381, 405]))
            A[136] *= sign
    (folder/CUTS.name).write_text(json.dumps(plans, default=int)+"\n")
    assert (folder/CUTS.name).read_bytes() == CUTS.read_bytes()
    print("Regenerated the twelve profile modules and four plans byte for byte.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", type=Path, help="optional LP search, fresh directory")
    args = parser.parse_args()
    repair()
    data = matrix()
    replay(data)
    exclusion(data)
    if args.regenerate:
        regenerate(data, args.regenerate)
