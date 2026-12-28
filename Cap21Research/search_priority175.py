"""Optional LP reconstruction of the 45 prices at order 175.

The recorded schedule makes residual-only targeting reproducible. No
optimization result is trusted by priority175.py or the Lean proofs.
"""
import json
from math import comb
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from priority175 import Grid, baseline
from search_capped177 import pair_values


def constraints(g, pair, cell):
    s, k, peak = cell
    H = peak
    names = list(g.names[:12]) + ["pen", "reach", "C"]
    rhs = list(g.rhs[g.cells.index((s, k)), :12]) + [0, 40*(175-s), -((s-20-k)//11)]

    # Each possible bare loss gives a different range of terminal sums.
    width = g.widths[g.stay]-2*g.loss
    slot, total = np.nonzero(np.arange(43) <= width[:, None])
    stay = g.stay[slot]
    lower = g.seven[stay]-2*g.loss[slot]
    # Duplicate preliminary rows for the two possible charges. One flag
    # applies simultaneously to every suffix containing a given deletion.
    pre = np.arange(g.first, g.final)
    index = np.r_[stay, pre, pre, pre]
    host = np.r_[stay, pre, pre, pre+len(pre)]
    m, b, a, q = g.indexed[index].T
    e = np.r_[np.zeros(len(stay), int), g.e, g.e, g.e]
    B = np.r_[b[:len(stay)]-g.loss[slot], g.B, g.B, g.B]
    height = 2*e+B
    u = np.arange(len(index))-len(stay)
    preliminary = (u >= 0) & (u < 2*len(pre))
    last = u >= 2*len(pre)
    bad = preliminary & (u >= len(pre))
    chosen = last | ((u < 0) & (B <= H))

    base = g.A[host, :12].T.copy()
    base[4] -= 2*g.marked[host]
    base[3, :len(stay)] += pair[k, total]
    base[4, :len(stay)] -= total
    base[5, :len(stay)] -= g.loss[slot]
    base[11, :len(stay)] = chosen[:len(stay)]
    active = list(base)
    active.append(np.r_[-np.maximum(0, lower-total), np.zeros(3*len(pre), int)])
    active.append(q*(m-q)+2*chosen*(21*b-9*a+m-q))
    active.append(-bad.astype(int))
    loss = preliminary*(np.minimum(8, e)+(~bad)*e)
    for h in range(H, 27):
        early = preliminary & (height > h)
        for key, degree, credit in (("a", B, 8), ("t", b, 8+a)):
            capacity = np.maximum(0, np.minimum(q-8, (h-degree)//2))
            active.append(np.where(early, credit, capacity-loss))
            names.append(key+str(h))
            rhs.append(16+8*k)

    off = np.zeros((len(names), len(g.I)), dtype=int)
    off[:12] = g.I[:, :12].T
    off[7:9] = g.G[s], g.H[s]
    m, b, _, q = g.offrows.T
    holes = np.array([min(20, comb(24-int(d), 3)-1) for d in m+b])
    off[13] = q*(m-q)+2*holes
    idle = np.zeros((len(names), g.cap+1), dtype=int)
    idle[2] = idle[4] = -g.degrees
    idle[3] = g.deficiency[k]
    matrix = np.column_stack((np.array(active), off, idle))
    ends = np.cumsum([0, len(stay), 2*len(pre), len(pre), len(g.I), g.cap+1])
    allow = np.ones(ends[-1], bool)
    allow[:len(index)] = (~preliminary | (height >= H)) & (~last | (height <= H))
    counts = [s-k-1, k, 1, 175-s, 2*(175-s)]
    return names, matrix, np.array(rhs), counts, ends, allow


def propose(g, pair, cell, pool):
    """Add violated host constraints to a small LP until all pass."""
    names, mat, rhs, counts, ends, allow = constraints(g, pair, cell)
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


def integer_prices(g, k, weights, slope_limit):
    scale = min(4000000, int(8000000/max(map(abs, weights.values()))))
    p = {n: round(scale*x) for n, x in weights.items() if round(scale*x)}
    pen = min(p.pop("pen", 0), 2*p.get("paid", 0))
    tag = g.deficiency[k]*p.get("Z", 0)-g.degrees*p.get("paid", 0)
    slopes = {0, -pen}
    for i in range(1, g.cap+1):
        slope = int(min((tag[j]-tag[i])//(j-i) for j in range(i)))
        if -pen <= slope <= slope_limit:
            slopes.add(slope)
    lines = [[x, int(max(tag-x*g.degrees))] for x in sorted(slopes)]
    width = g.widths[g.stay]-2*g.loss
    lower = g.seven[g.stay]-2*g.loss
    cost = np.array([2*b+x*(lower if x < 0 else width) for x, b in lines])
    return dict(p=p, pen=pen, lines=[lines[i] for i in sorted(set(cost.argmin(0)))])


# (initial support, preterminal count, new peak)
TARGETS = [
    (33, 13, 10), (86, 18, 6), (98, 31, 2), (85, 37, 7), (35, 15, 6), (86, 39, 4),
    (68, 42, 2), (87, 26, 3), (37, 16, 8), (88, 28, 6), (41, 21, 7), (86, 20, 5),
    (40, 20, 5), (89, 26, 5), (46, 20, 7), (94, 22, 4), (47, 23, 6), (92, 30, 4),
    (51, 20, 12), (95, 37, 3), (48, 21, 3), (75, 27, 5), (26, 6, 11), (90, 37, 2),
    (64, 32, 2), (97, 21, 9), (27, 7, 11), (108, 37, 6), (54, 22, 10), (75, 27, 4),
    (155, 44, 2), (109, 43, 4), (51, 22, 5), (63, 26, 8), (28, 8, 12), (121, 32, 2),
    (56, 24, 7), (105, 28, 3), (57, 21, 6), (61, 22, 5), (27, 7, 9), (71, 21, 12),
    (28, 8, 10), (99, 22, 8), (57, 23, 4), (72, 23, 9), (29, 9, 13), (136, 34, 5),
    (142, 38, 2), (97, 33, 9), (104, 24, 7), (72, 34, 3), (100, 34, 5), (43, 21, 9),
    (29, 9, 9), (50, 18, 9), (28, 8, 8), (30, 10, 12), (95, 24, 14), (68, 22, 7),
    (30, 9, 11),
]


def convert(item):
    """Seed the search by rescaling old cut levels and merging ties."""
    p = {}
    for key, value in item["p"].items():
        if key[0] in "at" and key[1:].isdigit():
            key = key[0]+str(2*int(key[1:])//3)
        p[key] = p.get(key, 0)+value
    return {**item, "p": p}


def search():
    original = baseline()
    grid = Grid()
    pair = pair_values(grid)
    seeds = json.loads(Path(__file__).with_name("prices176.json").read_text())
    items = [convert(x) for x in seeds]
    scores = [grid.certificate(x)[1] for x in items]
    best = np.maximum.reduce(scores)
    assert (best <= 0).sum() == 31949
    pool = set()
    for i, cell in enumerate(TARGETS):
        s, k, H = cell
        j = grid.cells.index((s, k))
        # A common feasible label e,B with 2e+B=H and e+B<=13
        # gives the old peak 3e+2B-26=2H-e-26. This guides LP
        # selection only. It imposes no restriction on the new proof.
        assert any(original[2*H-e-3, j] <= 0 for e in range(max(0, H-13), H//2+1))
        assert best[H-2, j] <= 0
        if i == 46:
            # Restart with smaller slope bounds to keep intercepts in range.
            pool.clear()
        weights = propose(grid, pair, cell, pool)
        item = integer_prices(grid, k, weights, 10**9 if i < 46 else 20_000_000)
        value = grid.certificate(item)[1]
        assert value[H-2, j] > 0
        items.append(item)
        scores.append(value)
        np.maximum(best, value, out=best)
        print("Target", i+1, cell, "remaining", (best <= 0).sum(), flush=True)
    assert best.min() >= 1_000_000
    hit = (np.stack(scores) >= 1_000_000).reshape(len(items), -1)
    todo = np.ones(hit.shape[1], bool)
    use = []
    while todo.any():
        i = int((hit & todo).sum(1).argmax())
        assert (hit[i] & todo).any()
        todo &= ~hit[i]
        use.append(i)
    for i in use[::-1]:
        if hit[[j for j in use if j != i]].any(0).all():
            use.remove(i)
    assert len(use) == 45 and sum(i < 90 for i in use) == 3
    return [items[i] for i in use]


def audit_lines(prices):
    """Cross-check each direction at a cell where it helps the cover."""
    g = Grid()
    scores = np.stack([g.certificate(item)[1] for item in prices])
    unique = (scores >= 1000000).sum(0) == 1
    pair = pair_values(g)

    def direct(item, cell):
        # Here both terminal degrees are enumerated via pair_values, without
        # the supporting lines. The input columns are still integers.
        names, mat, rhs, counts, ends, allow = constraints(g, pair, cell)
        p = item["p"]
        rates = np.array([item["pen"] if n == "pen" else p.get(n, 0) for n in names])
        assert mat.dtype == np.int64 and np.abs(mat).max() <= 500000
        assert len(rates) <= 100 and np.abs(rates).max() <= 16000000
        assert 100*500000*16000000*(sum(counts)+1) < 2**63
        value = rates @ mat
        margin = int(rates @ rhs)
        for lo, hi, n in zip(ends, ends[1:], counts):
            margin -= n*int(value[lo:hi][allow[lo:hi]].max())
        return margin

    equal = 0
    for j, item in enumerate(prices):
        i, r = np.argwhere(unique & (scores[j] >= 1000000))[0]
        cell = (*g.cells[r], g.peaks[i])
        margin = direct(item, cell)
        assert margin >= scores[j, i, r] > 0
        equal += int(margin == scores[j, i, r])
    limiting = direct(prices[9], (79, 30, 2))
    assert equal == 9 and limiting == 6787380
    print(f"All 45 direct checks passed, {equal} equal. Direct limiting surplus {limiting}.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    prices = json.loads(Path(__file__).with_name("prices175.json").read_text())
    assert search() == prices
    audit_lines(prices)
    print("All 61 residual targets and 45 retained directions reproduced.")
