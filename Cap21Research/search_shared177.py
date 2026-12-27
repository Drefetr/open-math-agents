"""Replay the shared extinction constraints at (94,35,-20).

Integer replay uses every host column from search_exact177.full_domain.
Only optional regeneration uses floating point optimisation.
"""
import argparse
import json
from math import lcm
from pathlib import Path

import numpy as np

from live177 import DEN, archived, check_stage, split_counts, stage_counts
from paired_search import ROLES
from search_exact177 import (BANDS, SMALL, canonical, full_domain, layer_grid,
                             layer_rows, possible, reconstruct)
from search_live177 import build_matrix

CUTS = Path(__file__).with_name("shared_cuts177.json")
VERTICES = [(1, 1), (1, 16), (2, 18), (3, 19), (13, 24), (20, 27), (23, 28), (28, 28)]


def corner(i, j):
    if (i, j) == (1, 1):
        return archived("LayerBands177", "BandOne177")
    return archived("SharedCorners177", f"Corner{i}_{j}_177")


def matrix():
    A, rhs, eq, z, roles, data, labels = build_matrix(
        False, False, False, True, False, 386, True, None, range(1, 20), True, 5,
        nine=True, stage=True, domain=full_domain, aggregate=True)
    rows, ct = layer_rows(z, roles, data, labels)
    m, b, _, q, e, _, l, r = data.T
    loss, v, j, h = labels.T
    g = l+r-m+q-2*(b-loss)
    gone = (roles == 1) | (roles == 2)
    stay = roles == 0
    light = stay & (q == 8) & (v == 0)
    broad = stay & (g <= 8) & (v == 0)
    mid = light | (broad & (q-8 <= g))
    for sel in (light, broad):
        B = stay*(~sel)*(g+j-8*v-h)
        for t in range(22):
            overflow = gone*(np.maximum(0, 8+e-t)+np.maximum(0, e-8))
            rows.append(2*(B+sel*(g-8)+overflow) + 2*z)
    # Nonempty count allows at most all 58 survivors. Zero forces mass zero.
    rows.extend([2*(stay*(~mid)*(g+j-8*v-h)+mid*(q-8)+gone*np.maximum(0, e-11))+z,
                 light, broad, broad.astype(int)-light, -light.astype(int), -broad.astype(int)])
    assert not np.any(rhs % DEN)
    coeff = 16-2*np.arange(22)
    targets = np.array([np.r_[(ct*np.array([[i], [k]])).ravel(), coeff*i, coeff*k,
                              10*i, i, k, k-i, -58*(i > 0), -58*(k > 0), rhs//DEN]
                        for i, k in layer_grid()])
    n = len(rows)
    assert np.bincount(roles).tolist() == [135744, 23387, 5253, 82995]
    assert eq[1:5].all() and targets[0, n+1:n+5].tolist() == [58, 35, 1, 83]
    return np.vstack([rows, A]), targets, np.r_[np.zeros(n, bool), eq], n, roles, data, labels


def excluded(pack, cut):
    """An integer upper bound for the weighted sum over every host group."""
    A, rhs, eq, n, roles, _, _ = pack
    assert A.dtype == rhs.dtype == np.int64
    assert all(type(i) is type(v) is int and 0 <= i < len(eq) and (eq[i] or v >= 0)
               for i, v in cut)
    idx, pr = np.array(cut, dtype=np.int64).T
    block = A[idx]
    bound = max(abs(int(t)) for t in (block.min(), block.max(), rhs.min(), rhs.max()))
    assert sum(abs(v) for _, v in cut)*bound < 2**63
    values = pr @ block
    upper = sum(int(count)*int(values[roles == r].max())
                for r, count in enumerate(rhs[0, n+1:n+5]))
    return {p for p, score in zip(layer_grid(), rhs[:, idx] @ pr) if int(score) > upper}


def passed(rows, den, pairs):
    """Independent row replay with every original threshold and one d per selector."""
    check_stage(rows, den)
    (a, f, b, z, _, p), _, _ = split_counts(rows, den)
    (size, F, B, S, slack), _, _ = stage_counts(rows, den, True)
    assert slack == z
    middle = b
    for count, role, (m, bare, _, q, _, _, y, t), (loss, v, _, _) in rows:
        g = y+t-m+q-2*(bare-loss)
        if role == "stay" and v == 0 and q != 8 and g <= 8:
            middle += count*min(0, q-8-g)
    # At M >= 21 all 8+e-M overflows vanish and the RHS is nondecreasing.
    over = [sum(n*(max(0, 8+d[4]-u)+max(0, d[4]-8))
                for n, r, d, _ in rows if r in ("pre", "last")) for u in range(22)]
    light, broad = (possible(rows, den, w) for w in (False, True))
    return {(i, j) for i, j in pairs
            if i in light and j in broad and a >= i*den and size >= j*den
            and (i == 0) == (a == 0) and (j == 0) == (size == 0)
            and size-a >= (j-i)*den and 10*i*den <= 2*(middle+p)+z
            and all(f <= (t-8)*i*den+o+b+z and F <= (t-8)*j*den+o+B+S+z
                    for t, o in enumerate(over))}


def area(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def mixture(p, verts):
    """Triangulate an ordered convex polygon. Return integer barycentric weights."""
    if p in verts:
        return [(1, p)]
    for b, c in zip(verts[1:], verts[2:]):
        a = verts[0]
        coeff = [area(p, b, c), area(p, c, a), area(p, a, b)]
        if max(coeff) <= 0:
            coeff = [-v for v in coeff]
        if min(coeff) >= 0 and sum(coeff):
            return [(n, v) for n, v in zip(coeff, (a, b, c)) if n]
    return []


def replay(pack, cuts):
    grid = layer_grid()
    for name, _, _, den in SMALL:
        rows = archived("Layers177", name)
        result = passed(rows, den, grid)
        assert result == ({(3, 3), (4, 4)} if name == "Nested177" else set())
        print(name, "remaining pairs", sorted(result))
    no = set().union(*(excluded(pack, cut) for cut in cuts))
    corners = {v: corner(*v) for v in VERTICES}
    den = {p: sum(n for n, r, _, _ in rows if r == "last") for p, rows in corners.items()}
    yes = set()
    for p in grid:
        parts = mixture(p, VERTICES)
        if not parts:
            continue
        # Integer multiples preserve all parity conditions. Recheck each
        # mixed assignment, including first-step presence and both sides.
        d = lcm(*(den[v] for _, v in parts))
        rows = [(k*(d//den[v])*n, r, data, label)
                for k, v in parts for n, r, data, label in corners[v]]
        assert passed(rows, d*sum(k for k, _ in parts), [p]) == {p}
        yes.add(p)
    assert yes.isdisjoint(no) and yes | no == set(grid)
    assert (len(yes), len(no)) == (289, 414)
    assert {i for i, j in yes if i == j} == set(range(1, 29))
    print("177 shared layers, 703 pairs, 289 witnessed, 414 excluded by integer replay.")


def regenerate(pack):
    """Visit unexplored counts farthest from the previous feasible probes.

    A new feasible point certifies the convex hull with earlier points.
    A separating price can simultaneously remove many unexplored pairs.
    """
    from itertools import combinations
    from scipy.optimize import linprog

    A, targets, eq, n, roles, data, labels = pack
    grid = layer_grid()
    source = {(r, *a[:6], a[6]+a[7], *u)
              for name, _, _, _ in BANDS+SMALL
              for _, r, a, u in archived("LayerBands177" if name.startswith("Band")
                                         else "Layers177", name)}
    keep = np.array([(ROLES[r], *d[:6], d[6]+d[7], *u) in source
                     for r, d, u in zip(roles, data, labels)])
    first = (roles == 1) & (data[:, 3] == 21) & (data[:, 4] == 13)
    keep |= first
    offsets = np.r_[0, np.cumsum(np.bincount(roles))]
    artificial = np.arange(len(eq)) < n
    no, yes, cuts = set(), [], []

    def known(p):
        if p in yes or p in no:
            return True
        for a, b in combinations(yes, 2):
            if area(a, b, p) == 0 and all(min(x, y) <= z <= max(x, y) for x, y, z in zip(a, b, p)):
                return True
        return any(area(*tri) and mixture(p, tri) for tri in combinations(yes, 3))

    def priority(p):
        dist = min((sum((a-b)**2 for a, b in zip(p, q)) for q in yes), default=0)
        return dist, p[1], p[1]-p[0]

    while remaining := [p for p in grid if not known(p)]:
        p = max(remaining, key=priority)
        rhs = targets[grid.index(p)]
        for _ in range(300):
            cols = np.flatnonzero(keep)
            sub = np.column_stack([A[:, cols], artificial])
            lp = linprog(np.r_[np.zeros(len(cols)), 1], A_ub=-sub[~eq], b_ub=-rhs[~eq],
                         A_eq=sub[eq], b_eq=rhs[eq], method="highs-ds")
            if not lp.success:
                raise RuntimeError(lp.message)
            if lp.fun < 1e-7:
                rows, den = reconstruct(A[:, cols], rhs, eq, first[cols],
                                        roles[cols], data[cols], labels[cols])
                assert passed(rows, den, [p]) == {p}
                if p in VERTICES[1:]:
                    assert canonical(rows) == canonical(corner(*p))
                yes.append(p)
                break
            dual = np.zeros(len(rhs))
            dual[eq], dual[~eq] = lp.eqlin.marginals, -lp.ineqlin.marginals
            active = np.flatnonzero(dual)
            error = dual[active] @ A[active]
            if error.max() <= 1e-7:
                v = np.rint(dual*10**9).astype(np.int64)
                cut = [[int(a), int(v[a])] for a in np.flatnonzero(v)]
                gaps = excluded(pack, cut)
                assert p in gaps
                no.update(gaps)
                cuts.append(cut)
                break
            for lo, hi in zip(offsets, offsets[1:]):
                ix = lo+np.argpartition(error[lo:hi], -12)[-12:]
                keep[ix[error[ix] > 1e-7]] = True
        else:
            raise RuntimeError(f"Column generation stalled at {p}")
    assert set(VERTICES) <= set(yes)
    return cuts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", type=Path, help="optional SciPy and SymPy search, new output path")
    args = parser.parse_args()
    pack = matrix()
    prices = regenerate(pack) if args.regenerate else json.loads(CUTS.read_text())
    replay(pack, prices)
    if args.regenerate:
        with args.regenerate.open("x") as out:
            out.write("[\n"+",\n".join("  "+json.dumps(c, separators=(",", ":")) for c in prices)+"\n]\n")
