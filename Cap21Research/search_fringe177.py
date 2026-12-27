"""Integral broad-only survivor mass for the 123 first-deletion branches.

All branches attain the elementary lower bound. The default replay checks
the explicit profiles, every relevant host constraint and the two-unit
swap. Optional regeneration uses full-domain column generation. No solver
result is needed by Lean.
"""
import argparse
from collections import Counter
from pathlib import Path
import re

import numpy as np

from live177 import archived
from paired_search import ROLES
from search_exact177 import layer_grid
from search_first177 import (NoEnteringColumn, ROOTS, VERTICES, domain, find_basis,
                             initial_pool, mass, vertex)
from search_fork177 import FLAGS, extend, margins, matrix, support, validate, weights
from search_shared177 import passed

SOURCE = Path(__file__).with_name("lean")
GRID = layer_grid()
HISTOGRAM = [20, 38, 16, 14, 12, 10, 8, 4, 1]


def minimum(code, point):
    i, j = point
    return max(int(code[0]), j-i)


def branches(code):
    return [p for p in GRID if weights(p, VERTICES[code])]


def swap():
    """Exchange the left endpoints of two nonlive units. The host
    multiplicities and both terminal histograms are exactly preserved.
    """
    old = archived("FirstSmall177", "FirstLive177")
    new = archived("FringeRepair177", "Swap177", hosts_from=("FirstSmall177", "FirstLive177"))
    assert support(old) == (65, 0, 0) and support(new) == (64, 0, 0)
    assert mass(old) == mass(new) == {ROOTS["0"]: 64}
    assert [t for t in old if t[3][1]] == [t for t in new if t[3][1]]
    assert all(n % 64 == 0 for n, _, _, u in new if u[1])

    def counts(rows):
        return Counter({(r, *d, *u): n for n, r, d, u in rows})

    expected = counts(old)
    assert len(expected) == len(old) and len(counts(new)) == len(new)
    for host, i, j in [((8, 13, 2, 8), 17, 16), ((9, 12, 2, 9), 16, 17)]:
        expected["stay", *host, 0, 0, i, i, 0, 0, 0, 0] -= 1
        expected["stay", *host, 0, 0, j, i, 0, 0, 0, 0] += 1
    assert counts(new) == expected
    for rows in (old, new):
        points = {p for p in passed(rows, 64, GRID) if all(min(t) >= 0 for t in margins(rows, 64, p))}
        assert points == {(2, 2), (2, 3), (3, 3), (3, 4), (4, 4)}
    print("FirstLive177 rejected at 65/64. Swap177 attains H = 1 on the same five pairs.")


def read_blocks():
    for idx in range(1, 34):
        module = f"FringeBlock{(idx+2)//3:02d}_177"
        text = (SOURCE / f"{module}.lean").read_text()
        key = f"H{idx:02d}_177"
        rows = archived(module, key)
        desc = text.split(f"def block{idx:02d} : Block := ", 1)[1].splitlines()[0]
        u, v, h, parts = re.fullmatch(r"⟨⟨(true|false),(true|false)⟩,(\d+),\[(.+)\]⟩", desc).groups()
        code = "".join(str(int(flag == "true")) for flag in (u, v))
        points = [tuple(map(int, pair)) for pair in re.findall(r"⟨(\d+),(\d+)⟩", parts)]
        den = int(text.split(","+key+"Hosts,"+key+"Entries,?_⟩")[0].rsplit("refine ⟨", 1)[1])
        yield code, int(h), points, den, rows


def replay(pack):
    score, first = domain(pack)
    blocks = list(read_blocks())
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
            assert h <= 58 and bool(h) == (code[0] == "1")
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
            assert int(sums[-3]) == den*h
            assert points
            for p in points:
                assert p not in found and h == minimum(code, p)
                target = T[GRID.index(p)].astype(object)*den
                assert (sums >= target).all() and (sums[eq] == target[eq]).all()
                validate(rows, den, p, code, True)
                hist[h] += 1
                found.add(p)
        assert found == set(branches(code))
        seen.append(len(found))
        union.update(found)
        del lookup, A
    assert seen == [10, 10, 51, 52] and len(union) == 52
    assert hist == Counter(dict(enumerate(HISTOGRAM)))
    print("177 integral H, 33 assignments, 123/123 branches, 52 pairs, forks", seen)
    print("Minimum H from 0 to 8, branch counts", HISTOGRAM)


def propose(pack):
    """Use common weights for several count pairs by taking the maximum
    lower target in each row. Split a group if no proposal is found.
    """
    score, first = domain(pack)
    keep = initial_pool(pack)
    old = {(r, *d[:6], sum(d[6:]), *u) for c in FLAGS for p in VERTICES[c]
           for _, r, d, u in vertex(c, p)[1]}
    keep |= np.array([(ROLES[r], *d[:6], sum(d[6:]), *u) in old for r, d, u in zip(*pack[4:])])
    out = []
    for code in FLAGS:
        box = extend(pack, True, code)[0]
        bins = {}
        for p in branches(code):
            bins.setdefault(minimum(code, p), []).append(p)
        for h, points in bins.items():
            out.extend(fit_block(box, keep, score, first, code, h, points))
    return out


def fit_block(box, keep, score, first, code, h, points):
    A, T, eq, n, roles, data, labels = box
    eq, T = eq.copy(), T.copy()
    eq[-3] = True
    T[:, -3] = h
    indices = [GRID.index(p) for p in points]
    T[indices[0]] = T[indices].max(0)
    # At M = 22 the sufficient tail checks drop the trigger penalty.
    gone = np.isin(roles, (1, 2))
    penalty = 2*gone*np.maximum(0, data[:, 4]-8)
    A = np.vstack((A[:-1], A[111]-penalty, A[133]-penalty, A[-1]))
    tails = [-28*min(side) for side in zip(*points)]
    T = np.column_stack((T[:, :-1], np.tile(tails, (len(T), 1)), T[:, -1]))
    fixed = (A, T, np.r_[eq[:-1], False, False, False], n, roles, data, labels)
    try:
        rows, den = find_basis(fixed, keep, score, first, points[0], ROOTS[code[1]])
    except NoEnteringColumn:
        if len(points) == 1:
            raise
        mid = len(points)//2
        del A, fixed
        return (fit_block(box, keep, score, first, code, h, points[:mid]) +
                fit_block(box, keep, score, first, code, h, points[mid:]))
    assert support(rows)[0] == h*den and mass(rows)[ROOTS[code[1]]] >= den
    for p in points:
        validate(rows, den, p, code, True)
    return [(code, h, points, den, rows)]


def render(idx, record):
    """Use a distinct host once, then record the attached degree pairs."""
    code, h, points, den, rows = record
    key = f"H{idx:02d}_177"
    active, rest, entries = {}, [], []

    def nums(xs):
        return ",".join(map(str, xs))

    for n, role, (m, b, a, q, e, B, left, right), label in rows:
        if role == "stay":
            row = (m, b, a, q, e, B, 0)
            active[row] = n+active.get(row, 0)
            tag = nums([n, list(active).index(row), left, right])
            entries.append(f"  (⟨{tag}⟩,⟨{nums(label)}⟩)")
        else:
            assert left == right
            rest.append((n, role, (m, b, a, q, e, B, left)))
    hosts = []
    for n, role, row in [(n, "stay", x) for x, n in active.items()]+rest:
        on = "false" if role == "idle" else "true"
        hosts.append(f"  ({n},⟨{role},⟨{nums(row[:4])},{on}⟩,{nums(row[4:])}⟩)")
    result = f"def {key}Hosts : Profile := [\n"+",\n".join(hosts)+"]\n\n"
    result += f"def {key}Entries : Entries := [\n"+",\n".join(entries)+"]\n\n"
    flag = ",".join("true" if x == "1" else "false" for x in code)
    values = ",".join(f"⟨{i},{j}⟩" for i, j in points)
    return result+f"""def block{idx:02d} : Block := ⟨⟨{flag}⟩,{h},[{values}]⟩

theorem block{idx:02d}_ok : backed block{idx:02d} := by
  refine ⟨{den},{key}Hosts,{key}Entries,?_⟩
  decide +kernel

#print axioms block{idx:02d}_ok

"""


def regenerate(pack, folder):
    records = propose(pack)
    assert len(records) == 33
    folder.mkdir()
    for start in range(0, len(records), 3):
        text = """import FringeProfiles

/-! Common host and label assignments at a fixed integral broad-only count. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Fringe (Block)
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
        for i in range(start, start+3):
            text += render(i+1, records[i])
        text += "end Erdos151.Cap21.Limit.LiveCell\n"
        name = f"FringeBlock{start//3+1:02d}_177.lean"
        (folder/name).write_text(text)
        assert (folder/name).read_bytes() == (SOURCE/name).read_bytes()
    print("Reconstructed 33 profiles, all eleven Lean files identical.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", type=Path, help="optional SciPy and SymPy search, fresh folder")
    args = parser.parse_args()
    swap()
    pack = matrix()
    replay(pack)
    if args.regenerate:
        regenerate(pack, args.regenerate)
