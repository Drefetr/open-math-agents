"""Optional search for trajectory prices. Replay is independent of SciPy."""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

if __package__:
    from .replay import BETA, DEFAULT, Domain, Q, SIGNED, verify_prices
else:
    from replay import BETA, DEFAULT, Domain, Q, SIGNED, verify_prices


def solve(dom, mi, ci, support):
    """Find a separating price for one pivot. Only violated rows are added."""
    m = dom.peaks[mi]
    s, k = dom.cells[ci]
    cols = np.flatnonzero((dom.cut == -99) | (dom.cut > m))
    names = [dom.names[j] for j in cols]
    eligible = np.flatnonzero((np.arange(len(dom.A)) < dom.first)
                              | ((np.arange(len(dom.A)) < dom.final) & (dom.score >= m))
                              | ((np.arange(len(dom.A)) >= dom.final) & (dom.score <= m)))
    active = dom.A[np.ix_(eligible, cols)]
    active[:dom.first, names.index("reserve")] = 2*dom.exterior <= m+2*dom.width
    inactive = dom.I[:, cols].copy()
    inactive[:, names.index("G")] = dom.G[s]
    inactive[:, names.index("H")] = dom.H[s]
    cost = np.outer(dom.deficiency[k], cols == dom.index["Z"])
    idle = cost + np.outer(dom.degrees, dom.idle[cols])
    tag = cost + np.outer(dom.degrees, dom.tag[cols])
    matrix = np.vstack((active, inactive, idle, tag)).astype(float)
    stages = [0, dom.first, int(np.searchsorted(eligible, dom.final)), len(eligible),
              len(eligible)+len(inactive), len(matrix)-len(tag), len(matrix)]
    group = np.repeat(np.arange(6), np.diff(stages))
    # Six free variables upper-bound the row prices in the six groups.
    objective = np.r_[dom.rhs[ci, cols], -dom.counts[ci]]
    bounds = []
    for name in names:
        if name == "paid":
            bounds.append((1, 1))
        elif name in SIGNED:
            limit = 30 if name == "inactive" else 100
            bounds.append((-limit, limit))
        else:
            bounds.append((0, 20 if name == "reserve" else 3))
    bounds += [(None, None)]*6

    original = np.r_[eligible, len(dom.A)+np.arange(len(matrix)-len(eligible))]
    use = np.isin(original, support)
    use[stages[:-1]] = True
    use[stages[4]:] = True
    while True:
        rows = np.flatnonzero(use)
        constraints = np.c_[matrix[rows], -np.eye(6)[group[rows]]]
        lp = linprog(-objective, A_ub=constraints, b_ub=np.zeros(len(rows)),
                     bounds=bounds, method="highs-ds")
        if not lp.success:
            raise ArithmeticError(lp.message)
        violations = matrix @ lp.x[:-6] - lp.x[-6:][group]
        if violations.max() < 1e-6:
            break
        for start, stop in zip(stages, stages[1:]):
            chunk = violations[start:stop]
            if chunk.max() > 1e-6:
                batch = np.argpartition(chunk, -min(len(chunk), 8))[-8:] + start
                use[batch[violations[batch] > 1e-6]] = True
        if np.count_nonzero(use) == len(rows):
            raise ArithmeticError("cut generation stalled")
    # Retain binding rows to speed up the next pivot. This is only a heuristic.
    keep = original[rows[lp.ineqlin.marginals < -1e-7]]
    price = {key: round(100000*float(value)) for key, value in zip(names, lp.x[:-6])
             if round(100000*float(value))}
    if price.get("bare", 0) > 2 * price["paid"]:
        raise ArithmeticError("terminal anchor needs a smaller crossing price")
    return price, np.union1d(support, keep)


def search(destination, cap=20, order=162, archive=DEFAULT):
    if destination.resolve() == archive.resolve():
        raise ValueError("choose another output name for a fresh search")
    dom = Domain(cap, order)
    support = np.empty(0, dtype=int)
    directions = []
    best = None
    mi, ci = dom.peaks.index(-11), dom.cells.index((59, 18))
    while True:
        price, support = solve(dom, mi, ci, support)
        exact = dom.margins(price)
        print(dom.cells[ci],dom.peaks[mi],exact[mi,ci],flush=True)
        if exact[mi, ci] <= 0:
            raise ArithmeticError(f"no separating price at {dom.cells[ci]}, m={dom.peaks[mi]}")
        directions.append(price)
        best = exact if best is None else np.maximum(best, exact)
        left = np.count_nonzero(best <= 0)
        print(f"directions {len(directions)}, uncovered {left}", flush=True)
        if not left:
            break
        mi, ci = np.unravel_index(best.argmin(), best.shape)
    out = dict(parameters=[cap, order, Q, BETA], thresholds=list(dom.thresholds), directions=directions)
    destination.write_text(json.dumps(out, indent=2) + "\n")
    verify_prices(dom, destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    search(parser.parse_args().destination)
