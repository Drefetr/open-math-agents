"""Optional search at order 176, starting from the 112 order-177 prices.

Only cells left open by the original replay are eligible LP targets.
All coverage decisions use the full integer evaluation in reach176.py.
"""
import argparse
import json
from math import comb
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from reach176 import Grid, baseline, capped_grid, reprice
from search_capped177 import pair_values, trim


def constraints(g, pair, cell):
    s, k, peak = cell
    H = peak+26
    names = list(g.names[:12]) + ["pen", "reach", "C"]
    rhs = list(g.rhs[g.cells.index((s, k)), :12]) + [0, 40*(176-s), -((s-20-k)//11)]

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
    height = 3*e+2*B
    u = np.arange(len(index))-len(stay)
    preliminary = (u >= 0) & (u < 2*len(pre))
    last = u >= 2*len(pre)
    bad = preliminary & (u >= len(pre))
    chosen = last | ((u < 0) & (2*B <= H))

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
    for h in range(H, 40):
        early = preliminary & (height > h)
        for key, degree, credit in (("a", B, 8), ("t", b, 8+a)):
            capacity = np.maximum(0, np.minimum(q-8, (h-2*degree)//3))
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
    counts = [s-k-1, k, 1, 176-s, 2*(176-s)]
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


def integer_prices(g, k, weights):
    scale = min(4000000, int(8000000/max(map(abs, weights.values()))))
    p = {n: round(scale*x) for n, x in weights.items() if round(scale*x)}
    pen = min(p.pop("pen", 0), 2*p.get("paid", 0))
    tag = g.deficiency[k]*p.get("Z", 0)-g.degrees*p.get("paid", 0)
    slopes = {0, -pen}
    for i in range(1, g.cap+1):
        slope = int(min((tag[j]-tag[i])//(j-i) for j in range(i)))
        if slope >= -pen:
            slopes.add(slope)
    lines = [[x, int(max(tag-x*g.degrees))] for x in sorted(slopes)]
    width = g.widths[g.stay]-2*g.loss
    lower = g.seven[g.stay]-2*g.loss
    cost = np.array([2*b+x*(lower if x < 0 else width) for x, b in lines])
    return dict(p=p, pen=pen, lines=[lines[i] for i in sorted(set(cost.argmin(0)))])


def search():
    original = baseline(capped_grid())
    g = Grid()
    pair = pair_values(g)
    best = np.full_like(original, np.iinfo(np.int64).min)
    prices, hits, pool = [], [], set()

    def add(item):
        _, scores = g.certificate(item)
        np.maximum(best, scores, out=best)
        hits.append((scores > 0).ravel())
        prices.append(item)
        return scores

    for item in json.loads(Path(__file__).with_name("prices177.json").read_text()):
        add(reprice(item))
    assert not ((original > 0) & (best <= 0)).any()
    while best.min() <= 0:
        if len(prices) % 2 == 0:
            i, j = np.unravel_index(best.argmin(), best.shape)
        else:
            i = (best <= 0).sum(1).argmax()
            todo = np.flatnonzero(best[i] <= 0)
            j = todo[len(todo)//2]
        s, k = g.cells[j]
        cell = (s, k, g.peaks[i])
        assert best[i, j] <= 0 and original[i, j] <= 0
        item = integer_prices(g, k, propose(g, pair, cell, pool))
        gap = add(item)[i, j]
        if gap <= 0:
            raise ArithmeticError(f"Rounded price failed at {cell}")
        print(len(prices), cell, int(gap), "remaining", (best <= 0).sum(), flush=True)
    return [prices[j] for j in trim(hits)]


def audit_lines():
    """Cross-check each direction at a cell where only that direction works."""
    g = Grid()
    prices = json.loads(Path(__file__).with_name("prices176.json").read_text())
    scores = np.stack([g.certificate(item)[1] for item in prices])
    unique = (scores > 0).sum(0) == 1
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
        i, r = np.argwhere(unique & (scores[j] > 0))[0]
        cell = (*g.cells[r], g.peaks[i])
        margin = direct(item, cell)
        assert margin >= scores[j, i, r] > 0
        equal += int(margin == scores[j, i, r])
    assert len(prices) == 90 and equal == 25
    limiting = direct(prices[32], (71, 36, -18))
    assert limiting == 745032
    print(f"All 90 unique-cell checks passed, {equal} equal. Direct limiting surplus {limiting}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--audit-lines", action="store_true",
                        help="test the supplied prices by direct degree enumeration")
    args = parser.parse_args()
    if args.audit_lines:
        if args.output:
            parser.error("the degree audit does not write an output file")
        audit_lines()
        raise SystemExit
    if not args.output:
        parser.error("supply a fresh output path for the optional search")
    result = search()
    with args.output.open("x") as f:
        f.write("[\n"+",\n".join(json.dumps(x, separators=(",", ":")) for x in result)+"\n]\n")
    print(f"Retained {len(result)} directions")
