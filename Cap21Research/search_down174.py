"""Optional reconstruction of the 105 residual-grid prices for order 174.

Run with one BLAS thread. The linear programs only suggest directions.
down174.py independently checks all integer bounds without an LP solver.
"""
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from down174 import Grid
from search_capped177 import pair_values
from search_priority175 import constraints, integer_prices


def contacts(g, pair, cell, limits):
    names, mat, rhs, counts, ends, allow = constraints(g, pair, cell)
    s, k, peak = cell
    t = g.order-s
    rhs[13] = 40*t
    counts[3:] = [t, 2*t]
    allow[ends[2]:ends[3]] = 2*g.e+g.B == peak
    width = g.widths[g.stay]-2*g.loss
    slot, _ = np.nonzero(np.arange(43) <= width[:, None])
    pre = np.arange(g.first, g.final)
    m, b, a, q = np.r_[g.indexed[g.stay[slot]], g.indexed[pre],
                       g.indexed[pre], g.indexed[pre], g.offrows].T
    j = np.arange(len(m))
    active = j < ends[3]
    paid = active & (j >= ends[1])
    holes = (24-m-b)*(23-m-b)*(22-m-b)//6-1
    links = 2*(21*b-9*a+m-q)
    # Try several contact budgets during discovery. Only L30 survives
    # the final simplification, so only that price needs a graph proof.
    for limit in limits:
        supply = (m-q)*q + 2*(~active)*np.minimum(limit, holes)
        if limit == 20:
            names.append("del")
            col = supply+paid*links
            target = 2*t*(k+1) if k < 20 else -1_000_000
        else:
            names.append("L"+str(limit))
            col = supply-active*np.maximum(0, 2*(g.order-limit)-links)
            target = -2*g.order*max(0, s-limit)
        mat = np.vstack((mat, np.r_[col, np.zeros(22, int)]))
        rhs = np.r_[rhs, target]
    return names, mat, rhs, counts, ends, allow


def propose(g, pair, cell, pool, limits):
    """Add violated host constraints to a small LP until all pass."""
    names, mat, rhs, counts, ends, allow = contacts(g, pair, cell, limits)
    mat = mat.astype(float)
    groups = len(counts)
    exact = np.arange(groups+len(names)) < groups+3
    exact[groups+5] = True  # Bare crossings balance exactly.
    target = np.r_[counts, rhs]
    group = np.repeat(np.arange(groups), np.diff(ends))
    use = np.zeros(len(allow), bool)
    use[list(pool)] = True
    rng = np.random.default_rng(878)
    for a, b in zip(ends, ends[1:]):
        use[rng.choice(np.flatnonzero(allow[a:b])+a, 20)] = True
    use[ends[4]:] = True
    use[[ends[1]-1, ends[2]-1, ends[2]+g.final-g.first-14, ends[3]]] = True
    use &= allow
    # The only funding constraint is pen <= 2*paid.
    funds = np.zeros((len(target), 1))
    funds[groups+12, 0] = 1
    funds[groups+4, 0] = -2
    for _ in range(120):
        cols = np.flatnonzero(use)
        data = np.vstack((np.eye(groups)[group[cols]].T, mat[:, cols]))
        data = np.column_stack((data, funds))
        lp = linprog(np.r_[np.zeros(data.shape[1]), 1.],
                     A_ub=-np.column_stack((data[~exact], np.ones((~exact).sum()))),
                     b_ub=-target[~exact],
                     A_eq=np.column_stack((data[exact], np.zeros(exact.sum()))),
                     b_eq=target[exact], method="highs-ds")
        if not lp.success:
            raise ArithmeticError(lp.message)
        prices = np.zeros(len(target))
        prices[exact] = lp.eqlin.marginals
        prices[~exact] = -lp.ineqlin.marginals
        coeff = prices[groups:]
        error = prices[:groups][group]+coeff @ mat
        error[~allow] = -np.inf
        if lp.fun < 1e-7:
            raise ArithmeticError(f"No separator found at {cell}")
        if error.max() < 1e-7:
            pool.update(int(i) for i, z in zip(cols, lp.x) if z > 1e-8)
            return {n: float(x) for n, x in zip(names, coeff) if abs(x) > 1e-9}
        for a, b in zip(ends, ends[1:]):
            values = error[a:b]
            top = np.argpartition(values, -8)[-8:]
            use[a+top[values[top] > 1e-8]] = True
    raise ArithmeticError("Column generation stalled")


EXACT = [
    (139, 37, 3), (76, 17, 6), (25, 5, 18), (75, 36, 6), (99, 19, 2), (95, 33, 2),
    (25, 5, 10), (87, 39, 4), (112, 36, 3), (59, 33, 8), (73, 23, 6), (100, 39, 2),
    (86, 32, 14), (24, 4, 14), (88, 32, 6), (31, 11, 9), (89, 35, 5), (105, 28, 16),
    (83, 24, 4), (26, 6, 14), (53, 21, 8), (100, 34, 4), (84, 19, 12), (106, 28, 13),
    (81, 26, 2), (101, 26, 12), (64, 31, 6), (102, 22, 6), (86, 30, 3), (70, 27, 8),
    (91, 30, 5), (102, 32, 3), (44, 19, 10), (47, 11, 8), (101, 26, 10), (80, 19, 8),
    (76, 32, 4), (32, 12, 7), (80, 26, 13),
]
EXTENDED = [
    (26, 6, 11), (104, 34, 2), (27, 7, 11), (52, 19, 7), (29, 9, 10), (97, 24, 5),
    (140, 37, 18), (70, 27, 3), (32, 12, 8), (98, 22, 2), (33, 11, 9), (44, 16, 6),
    (140, 37, 14), (78, 24, 8), (40, 17, 8), (85, 32, 4), (93, 28, 3), (70, 21, 4),
    (101, 26, 8), (46, 21, 7), (57, 15, 14), (110, 24, 2), (57, 15, 12), (97, 29, 5),
    (34, 14, 7), (98, 26, 4), (34, 14, 9), (86, 29, 2), (29, 9, 9), (72, 19, 5),
    (42, 20, 6), (73, 20, 5), (31, 9, 11), (107, 27, 5), (58, 19, 13), (90, 33, 4),
    (34, 14, 8), (65, 29, 4), (58, 19, 12), (131, 46, 2), (30, 10, 10), (57, 25, 6),
    (43, 20, 5), (57, 17, 10), (58, 20, 12), (114, 28, 4), (31, 9, 10), (54, 22, 7),
    (129, 33, 3), (70, 28, 7), (28, 8, 13), (32, 11, 10), (28, 8, 12), (46, 19, 6),
    (58, 20, 10), (97, 36, 8), (27, 7, 10), (38, 16, 7), (33, 8, 12), (89, 33, 3),
    (28, 8, 10), (45, 23, 5), (30, 10, 9), (60, 21, 6), (28, 8, 11), (30, 10, 12),
    (66, 24, 5), (35, 11, 11), (95, 31, 4), (71, 29, 6), (43, 20, 8), (82, 21, 7),
    (31, 10, 9), (35, 12, 10),
]
SIMPLE = [
    (26, 6, 11), (41, 18, 8), (28, 8, 10), (41, 15, 6), (42, 20, 7), (44, 21, 7),
    (30, 9, 11), (45, 20, 7), (30, 9, 10), (35, 12, 8), (42, 20, 6), (40, 18, 7),
    (43, 19, 6), (38, 18, 9), (31, 9, 11), (38, 15, 9), (31, 9, 10), (38, 17, 8),
    (30, 10, 9), (42, 19, 9), (28, 8, 13), (48, 21, 7), (44, 22, 5), (42, 20, 8),
    (32, 11, 10), (42, 19, 8), (38, 18, 2), (38, 15, 8), (28, 8, 12), (41, 19, 7),
    (30, 10, 12), (43, 20, 8), (30, 10, 8), (31, 10, 9), (28, 8, 9), (31, 10, 10),
    (33, 12, 9), (44, 21, 6), (45, 21, 5), (30, 10, 10), (33, 13, 8), (45, 20, 6),
    (28, 8, 11), (52, 20, 7), (31, 8, 13), (34, 12, 10), (31, 10, 12), (29, 9, 10),
    (26, 6, 12), (27, 7, 11),
]

def solve(g, pair, seeds, targets, limits):
    pool = set()
    items = list(seeds)
    best = np.maximum.reduce([g.certificate(d, limits=limits)[1] for d in items])
    print(len(items), "directions leave", (best <= 0).sum(), "cells", flush=True)
    for s, k, h in targets:
        loc = (g.peaks.index(h), g.cells.index((s, k)))
        assert best[loc] <= 0
        weights = propose(g, pair, (s, k, h), pool, limits)
        item = integer_prices(g, k, weights, 20000000)
        np.maximum(best, g.certificate(item, limits=limits)[1], out=best)
        assert best[loc] > 0
        items.append(item)
    return items


def trim(g, prices):
    hit = np.array([(g.certificate(d)[1] > 0).ravel() for d in prices])
    rem = np.ones(hit.shape[1], bool)
    use = []
    while rem.any():
        j = int((hit & rem).sum(1).argmax())
        assert (hit[j] & rem).any()
        rem &= ~hit[j]
        use.append(j)
    for j in use[::-1]:
        if hit[[i for i in use if i != j]].any(0).all():
            use.remove(j)
    return [prices[i] for i in use]


def main():
    g = Grid()
    pair = pair_values(g)
    seeds = json.loads(Path(__file__).with_name("prices175.json").read_text())
    first = solve(g, pair, seeds, EXACT, ())
    wide = solve(g, pair, first, EXTENDED, (26, 30, 36, 42, 50, 20))
    reduced = [dict(d, p={k: v for k, v in d["p"].items()
                          if not k.startswith("L") and k != "del"}) for d in wide]
    last = solve(g, pair, reduced, SIMPLE, (30,))
    keep = [d for d in wide+last[len(seeds):]
            if not any((k.startswith("L") and k != "L30") or k == "del" for k in d["p"])]
    prices = trim(g, keep)
    assert prices == json.loads(Path(__file__).with_name("prices174.json").read_text())
    print("Reproduced all", len(prices), "directions.")


if __name__ == "__main__":
    main()
