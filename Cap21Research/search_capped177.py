"""Optional LP search for the order-177 capped suffix prices.

The LP proposes prices only. The choice of the next cell, the set cover
and the final test all use integer margins computed by capped177.py.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from capped177 import Capped


def pair_values(g):
    """At fixed total degree maximise over BOTH terminal degrees."""
    def tag(total):
        d = g.deficiency[:, max(0, total-g.cap):min(g.cap, total)+1]
        return (d+d[:, ::-1]).max(1)
    return np.stack([tag(t) for t in range(2*g.cap+1)], axis=1)


def constraints(g, pair, cell):
    s, k, m = cell
    row = g.cells.index((s, k))
    names = list(g.names[:12]) + ["pen"]
    for r in range(m+1, g.width+1):
        names.extend((f"cs{r}", f"ts{r}"))
    idx = [g.index[t] for t in names if t != "pen"]
    matrix = np.insert(g.A[:, idx], 12, 0, axis=1)
    rhs = np.insert(g.rhs[row, idx], 12, 0)
    matrix[:, 4] -= 2*g.marked
    matrix[:g.first, 11] = 2*g.exterior <= m+2*g.width

    # For search only, also test the two capacities above the highest
    # score. Both equal the initial excess there. No such price is
    # needed by the integer cover or exported to the certificate.
    limit = g.A[:, g.index["root"]].copy()
    pre = slice(g.first, g.final)
    loss = (limit-g.A[:, g.index["energy"]])//2
    limit[pre] -= np.minimum(8, loss[pre])
    matrix = np.column_stack((matrix, limit, limit))
    rhs = np.r_[rhs, 16+8*k, 16+8*k]
    names += ["limitC", "limitT"]

    i, t = np.nonzero(np.arange(2*g.cap+1) <= g.widths[:, None])
    stay = matrix[i].T
    stay[3] += pair[k, t]
    stay[4] -= t
    stay[12] = -np.maximum(0, g.seven[i]-t)
    off = np.zeros((len(names), len(g.I)), dtype=int)
    off[:12] = g.I[:, :12].T
    off[7:9] = g.G[s], g.H[s]
    idle = np.zeros((len(names), g.cap+1), dtype=int)
    idle[2] = idle[4] = -g.degrees
    idle[3] = g.deficiency[k]
    blocks = [stay, matrix[pre].T, matrix[g.final:].T, off, idle]
    ends = np.cumsum([0]+[b.shape[1] for b in blocks])
    allow = np.ones(ends[-1], bool)
    allow[ends[1]:ends[2]] = g.score[pre] >= m
    allow[ends[2]:ends[3]] = g.score[g.final:] <= m
    counts = [s-k-1, k, 1, g.order-s, 2*(g.order-s)]
    return names, np.hstack(blocks).astype(float), rhs, counts, ends, allow


def propose(g, pair, cell, pool):
    """Add violated host constraints to a small LP until all pass."""
    names, mat, rhs, counts, ends, allow = constraints(g, pair, cell)
    groups = len(counts)
    exact = np.arange(groups+len(names)) < groups+3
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
    # Nonnegative funding multipliers impose pen <= 2*paid and
    # 2*pen <= bare on the dual price vector.
    funds = np.zeros((len(target), 2))
    funds[groups+12] = [1, 2]
    funds[groups+4, 0] = -2
    funds[groups+5, 1] = -1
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


def integer_prices(g, k, weights):
    scale = min(1500000, int(8000000/max(weights.values())))
    p = {n: round(scale*x) for n, x in weights.items() if n in g.index and round(scale*x)}
    pen = min(round(scale*weights.get("pen", 0)), 2*p.get("paid", 0), p.get("bare", 0)//2)
    tag = g.deficiency[k]*p.get("Z", 0)-g.degrees*p.get("paid", 0)
    slopes = {0, -pen}
    for i in range(1, g.cap+1):
        slope = int(min((tag[j]-tag[i])//(j-i) for j in range(i)))
        if slope >= -pen:
            slopes.add(slope)
    lines = [[x, int(max(tag-x*g.degrees))] for x in sorted(slopes)]
    cost = np.array([2*b+x*(g.seven if x < 0 else g.widths) for x, b in lines])
    return dict(p=p, pen=pen, lines=[lines[i] for i in sorted(set(cost.argmin(0)))])


def trim(hits):
    """Greedy cover followed by removal of redundant directions."""
    w = np.stack(hits)
    remaining = w.copy()
    keep = []
    while remaining.any():
        j = remaining.sum(1).argmax()
        keep.append(j)
        remaining[:, remaining[j].copy()] = False
    for j in keep[::-1]:
        if w[[i for i in keep if i != j]].any(0).all():
            keep.remove(j)
    if not w[keep].any(0).all():
        raise ArithmeticError("Incomplete cover")
    return keep


def search():
    g = Capped()
    pair = pair_values(g)
    best = np.full((len(g.peaks), len(g.cells)), -10**12, dtype=np.int64)
    prices, hits, pool = [], [], set()
    start = [(94, 35, -20), (98, 34, -17), (95, 35, -14), (140, 30, -22),
             (40, 10, 9), (94, 35, -10), (87, 34, -6), (25, 3, -6)]
    while best.min() <= 0:
        if start:
            s, k, m = start.pop(0)
            i, j = g.peaks.index(m), g.cells.index((s, k))
            if best[i, j] > 0:
                continue
        else:
            if len(prices) % 2 == 0:
                i, j = np.unravel_index(best.argmin(), best.shape)
            else:
                i = (best <= 0).sum(1).argmax()
                todo = np.flatnonzero(best[i] <= 0)
                j = todo[len(todo)//2]
            s, k = g.cells[j]
            m = g.peaks[i]
        item = integer_prices(g, k, propose(g, pair, (s, k, m), pool))
        _, scores = g.certificate(item)
        if scores[i, j] <= 0:
            raise ArithmeticError(f"Integer price failed at {(s,k,m)}")
        np.maximum(best, scores, out=best)
        hits.append((scores > 0).ravel())
        prices.append(item)
        print(len(prices), (s, k, m), int(scores[i, j]), "remaining", (best <= 0).sum(), flush=True)
    return [prices[j] for j in trim(hits)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = search()
    with args.output.open("x") as f:
        f.write("[\n"+",\n".join(json.dumps(x, separators=(",", ":")) for x in result)+"\n]\n")
    print(f"Retained {len(result)} directions")
