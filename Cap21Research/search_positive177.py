"""Positive bare crossings at (94,35,-20), over the full host domain.

Replay the positive assignments and the separating prices independently
of any solver. The one-copy first credit is restricted to initial labels.
Only the combined nonlive count is split in the two most constrained cases.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

import numpy as np

from live177 import archived
from paired_search import ROLES
from search177 import PairedDomain
from search_bare177 import crossing
from search_eight177 import (FLAGS, GRID, ROOTS, SOURCE, domain, extend, lean, light,
                             mass, matrix, minimum, pack, read_blocks, support, validate)
from search_fringe177 import render

CUTS = Path(__file__).with_name("positive_cuts177.json")
DRY = {("00", (10, 10)), ("10", (1, 8)), ("10", (4, 10))}


def assignments():
    for idx in range(1, 37):
        module = f"PositiveBlock{(idx+2)//3:02d}_177"
        text = (SOURCE / f"{module}.lean").read_text()
        key = f"P{idx:02d}_177"
        desc = text.split(f"def positiveBlock{idx:02d} : Block := ", 1)[1].splitlines()[0]
        u, v, h, parts = re.fullmatch(r"⟨⟨(true|false),(true|false)⟩,(\d+),\[(.+)\]⟩", desc).groups()
        code = "".join(str(int(flag == "true")) for flag in (u, v))
        points = [tuple(map(int, pair)) for pair in re.findall(r"⟨(\d+),(\d+)⟩", parts)]
        den = int(re.search(rf" (\d+) {key}Hosts {key}Entries ∧", text).group(1))
        yield code, int(h), points, den, archived(module, key)


def files(out):
    for i in range(0, len(out), 3):
        text = """import PositiveProfiles

/-! Direct positive crossing assignments for the indicated branches. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Fringe (Block)
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
        for num, rec in enumerate(out[i:i+3], i+1):
            k = f'{num:02d}'
            code, h, points, den, rows = rec
            assert crossing(rows) == den and light(rows) == den*(38-h)
            body = render(num, rec).split('theorem block')[0]
            text += body.replace('def block', 'def positiveBlock').replace(f'H{k}_', f'P{k}_')
            text += f"""theorem positiveBlock{k}_data :
    eightChecks positiveBlock{k} (38-positiveBlock{k}.amount) {den} P{k}_177Hosts P{k}_177Entries ∧
      bareMass P{k}_177Hosts P{k}_177Entries = {den} := by
  decide +kernel

theorem positiveBlock{k}_ok : backsOne positiveBlock{k} :=
  ⟨_,_,_,positiveBlock{k}_data⟩

#print axioms positiveBlock{k}_data
#print axioms positiveBlock{k}_ok

"""
        yield f"PositiveBlock{i//3+1:02d}_177.lean", text+'end Erdos151.Cap21.Limit.LiveCell\n'


def witnesses(data):
    blocks = list(assignments())
    for name, text in files(blocks):
        assert (SOURCE/name).read_text() == text
    prior = {(code, p) for code, _, points, _, _ in read_blocks() for p in points}
    assert len(prior) == 122 and DRY <= prior
    found = set()
    for code in FLAGS:
        A, T, eq, _, roles, hosts, tags = extend(data, True, code)[0]
        lookup = {(ROLES[r], *d, *u): i for i, (r, d, u) in enumerate(zip(roles, hosts, tags))}
        assert len(lookup) == len(roles)
        for flag, h, points, den, rows in blocks:
            if flag != code:
                continue
            assert crossing(rows) == den > 0 and support(rows)[0] == den*h
            assert light(rows) == den*(38-h) and mass(rows)[ROOTS[code[1]]] >= den
            ids = []
            for num, role, d, u in rows:
                key = (role, *d, *u)
                if key not in lookup:
                    key = (role, *d[:6], d[7], d[6], *u)
                ids.append(lookup[key])
            # Denominators are unrestricted. Keep the full integer products.
            sums = A[:, ids].astype(object) @ np.array([n for n, *_ in rows], dtype=object)
            assert int(sums[136]) == den*38 and points
            for p in points:
                assert (code, p) not in found and h == minimum(code, p)
                target = T[GRID.index(p)].astype(object)*den
                assert (sums >= target).all() and (sums[eq] == target[eq]).all()
                validate(rows, den, p, code, True)
                found.add((code, p))
        del lookup, A
    assert found == prior-DRY
    counts = Counter(code for code, p in found)
    assert [counts[c] for c in FLAGS] == [9, 10, 49, 51]
    assert len({p for _, p in found}) == 51
    print("177 positive X, 36 assignments, 119/122 branches on 51 pairs. X = 1 and minimum H.")
    print("Positive counts by fork 00/01/10/11", [counts[c] for c in FLAGS])


def costs(w, grid):
    """Reconstruct the 43 line bounds and 560 (q,r,b) bounds per plan."""
    rate = w[136]
    paid = w[149]+10*w[140]+w[45]+w[31]
    line = [int(x)*w[148]-paid*i for i, x in enumerate(grid.deficiency[35])]
    best = [max(line[i]+line[t-i] for i in range(max(0, t-21), min(t, 21)+1)) for t in range(43)]

    def reward(q, g, v, j, e):
        sel = not v and g <= 8
        outer = not v and (g <= 8 or g > q-4)
        bound = g+j-8*v-e
        return (w[289]*v+w[297]*(2*v+e)-w[290]*j-2*w[149]*max(0, 7-g)
                + 2*w[140]*(9*g-66 if sel else bound)+2*w.get(45, 0)*(q-8 if sel else bound)
                + w.get(381, 0)*(2*q-g-8 if outer else bound)
                + (w[137]-w[404])*(sel-(not v and q == 8))+rate*sel
                + 2*w[31]*(g-8 if not v and q == 8 else 0))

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


def exclusions(data):
    """Check all scores and both sides of 37 < A+H < 38.

    Row 136 is the broad survivor count. Replace its target by 37
    (negative rate), 38 (positive rate) or leave it unpriced. Row 406
    can be reused for X >= 1 since the initial ceiling is enforced on
    the domain itself. Rows 31 and 45 are the light contact bound at
    M = 15 and the broad crossing bound.
    """
    score, first = domain(data)
    grid = PairedDomain(21, 177)
    cuts = json.loads(CUTS.read_text())
    assert len(cuts) == 15
    gaps, covered = [], set()
    current = None
    for k, (code, pair, lo, hi, split, raw) in enumerate(cuts):
        pair = tuple(pair)
        assert (code, pair) in DRY and -20 <= lo <= hi <= 11 and split in (-37, 0, 38)
        if code != current:
            if current is not None:
                del A
            A, T, eq, _, roles, _, tags = extend(data, True, code)[0]
            A[406] = tags[:, 0]
            T[:, 406] = 1
            current = code
        assert (A[135]+abs(A[404]) == A[136]).all() and np.isin(A[136], (0, 1)).all()
        assert sorted(set(i for i, _ in raw)) == [i for i, _ in raw]
        assert all(type(i) is int and type(v) is int and 0 <= i < len(A)
                   and (eq[i] or v >= 0 or i == 136) for i, v in raw)
        weights = dict(raw)
        allowed = {31, 45, 136, 137, 140, 289, 290, 297, 381, 404, 406}
        assert set(weights) <= allowed | set(range(145, 289))
        assert code == "00" or not weights.get(404)
        w = [weights.get(i, 0) for i in range(len(A))]
        assert np.sign(w[136]) == np.sign(split) and w[406] > 0
        assert not w[296]  # Both sharpness modes.
        ix = np.flatnonzero(w)
        block = A[ix]
        assert max(-int(block.min()), int(block.max()))*sum(map(abs, w)) < 2**63
        val = np.array(w, dtype=np.int64)[ix] @ block
        target = list(map(int, T[GRID.index(pair)]))
        target[136] = abs(split)
        want = sum(t*v for t, v in zip(target, w))
        top = [int(val[(roles == i) & (score <= hi)].max()) for i in range(3)]
        top.append(int(val[roles == 3].max()))
        # Reserve one complete first copy at its actual initial labels.
        credit = top[1]-int(val[first & (score >= lo) & (score <= hi)].max())
        gap = want-sum(v*n for v, n in zip(top, (58, 35, 1, 83)))+credit
        assert credit >= 0 and gap > 0
        gaps.append(gap)
        for z in range(lo, hi+1):
            for size in (-37, 38):
                if split in (0, size):
                    covered.add((code, pair, z, size))

        slices = []
        for j in range(157, 289, 4):
            c, cs, t, ts = w[j:j+4]
            if any((c, cs, t, ts)):
                slices.append(((j-157)//4-19, c, t, cs, ts))
        paid = w[149]+10*w[140]+w[45]+w[31]
        summit = int(np.argmax(grid.deficiency[35]*w[148]-(paid+w[147])*np.arange(22)))
        bid = (*w[145:149], paid, *w[151:157], slices)
        flags = tuple("true" if ch == "1" else "false" for ch in code)
        plan = (bid, w[150], w[289], w[290], w[297], w[140], w[45], w[31], w[137], w[381],
                w[404], w[136], w[406], (*top, 0, 0), lo, hi, credit, summit, pair, flags)
        assert f'def p{k} : Plan := '+lean(plan) in (SOURCE/"PositivePlan.lean").read_text()
        a, b = costs(dict(enumerate(w)), grid)
        assert f'def c{k} : Caps := ⟨p{k},\n  {a},\n  {b}⟩' in (SOURCE/"PositiveCaps.lean").read_text()
        del block
    assert covered == {(f, p, z, s) for f, p in DRY for z in range(-20, 12) for s in (-37, 38)}
    assert min(gaps) == 54738343
    print("Forced X = 0", sorted(DRY))
    print("15 integer prices, all 32 first scores at Z = 0, minimum scaled gap", min(gaps))


def regenerate(data, folder):
    """Optional proposal pass with the equality X = 1 and A+H = 38.

    First try each old block together. If one point is infeasible, a
    failed call can discard an entire block. Revisit unassigned points
    individually with the new columns available. Failure proves nothing.
    """
    from search_first177 import NoEnteringColumn, initial_pool
    from search_fringe177 import fit_block

    score, first = domain(data)
    prior = list(read_blocks())
    out = []
    for grouped in (True, False):
        keep = initial_pool(data)
        seed = {(r, *d[:6], sum(d[6:]), *u)
                for *_, rows in prior+out for _, r, d, u in rows}
        keep |= np.array([(ROLES[r], *d[:6], sum(d[6:]), *u) in seed
                          for r, d, u in zip(*data[4:])])
        for code in FLAGS:
            todo = [(h, points) for f, h, points, _, _ in prior if f == code]
            if not grouped:
                found = {p for f, _, points, _, _ in out if f == code for p in points}
                pending = sorted({p for _, points in todo for p in points}-found)
                todo = [(minimum(code, p), [p]) for p in pending]
            if not todo:
                continue
            A, T, eq, n, roles, d, u = extend(data, True, code)[0]
            light_row = (roles == 0) & (d[:, 3] == 8) & (u[:, 1] == 0)
            box = (np.vstack((A[:-3], light_row, u[:, 0], A[-3:])),
                   np.column_stack((T[:, :-3], np.ones((len(T), 2), int), T[:, -3:])),
                   np.r_[eq[:-3], True, True, eq[-3:]], n, roles, d, u)
            del A
            for h, points in todo:
                box[1][:, -5] = 38-h
                try:
                    out.extend(fit_block(box, keep, score, first, code, h, points))
                except NoEnteringColumn:
                    continue
            del box
    expected = {(f, p) for f, _, points, _, _ in prior for p in points}-DRY
    assert {(f, p) for f, _, points, _, _ in out for p in points} == expected
    folder.mkdir(parents=True, exist_ok=False)
    for name, body in files(out):
        (folder/name).write_text(body)
    print("Regenerated", len(out), "positive blocks in", folder)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", type=Path, help="write proposed assignments in a new directory")
    args = parser.parse_args()
    data = matrix()
    witnesses(data)
    exclusions(data)
    if args.regenerate:
        regenerate(data, args.regenerate)
