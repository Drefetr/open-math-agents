"""Find a weighted assignment at one obstruction cell with paired degrees.

The LP only shortlists sample types. Its floating point objectives and any
solver status other than a verified feasible assignment have no proof role.
"""
import argparse
from pathlib import Path
import json

import numpy as np
from scipy.optimize import LinearConstraint, linprog, milp

from replay import Domain
from Cap20Research.replay import SIGNED, types
from check_profiles import check, expand


# Order -> (neighbourhood radius, first score, integer solver)
SETTINGS = {
    160: (.05, 9, "highs"),
    161: (.25, 6, "highs"),
    173: (.25, 11, "cp"),
    174: (.17, 7, "cp"),
    175: (.34, 7, "cp"),
    176: (.05, 8, "highs"),
    177: (.16, 7, "scip"),
    178: (.12, 8, "highs"),
}


def shortlist_prices(matrix, target, counts, names, sizes):
    """Solve a single continuous relaxation with all integer gap thresholds."""
    edges = np.r_[0, np.cumsum(sizes)]
    group = np.repeat(np.arange(6), sizes)
    bounds = [(-100, 100) if x in SIGNED else (1, 1) if x == "paid" else (0, 30)
              for x in names] + [(0, 100)]*(len(target)-len(names))
    use = np.zeros(len(matrix), dtype=bool)
    use[edges[:-1]] = True
    use[edges[4]:] = True
    for _ in range(300):
        ix = np.flatnonzero(use)
        rows = np.c_[matrix[ix], -np.eye(6)[group[ix]]]
        lp = linprog(-np.r_[target, -counts], A_ub=rows, b_ub=np.zeros(len(ix)),
                     bounds=bounds+[(None, None)]*6, method="highs-ds")
        if not lp.success:
            raise ArithmeticError(lp.message)
        error = matrix @ lp.x[:-6] - lp.x[-6:][group]
        if error.max() < 1e-6:
            return lp.x[:len(names)]
        for lo, hi in zip(edges, edges[1:]):
            take = np.argpartition(error[lo:hi], -min(hi-lo, 12))[-12:] + lo
            use[take[error[take] > 1e-6]] = True
    raise ArithmeticError("shortlisting stalled")


def candidates(dom, s, k, m, radius):
    cap = dom.cap
    ci = dom.cells.index((s, k))
    live = [tuple(x[1:]) for x in types(cap) if x[0]]
    idle = np.array([x[1:] for x in types(cap) if not x[0]], dtype=int)
    width = idle[:, 0]+2*idle[:, 1]
    choices = [x+(e, B, 0) for x in live for e in range(x[3]-7)
               for B in range(x[1]-x[2], x[1]+1)]
    allowed = np.r_[np.ones(dom.first, dtype=bool), dom.score[dom.first:dom.final] >= m,
                    dom.score[dom.final:] <= m]
    labels = np.array([x+(0, 0, 0) for x in live]+choices*2)[allowed]
    active = dom.A[allowed].copy()
    active[:dom.first, dom.index["reserve"]] = 2*dom.exterior <= m+2*dom.width
    off = dom.I.copy()
    off[:, dom.index["G"]] = dom.G[s]
    off[:, dom.index["H"]] = dom.H[s]

    def terminal(group):
        rows = np.outer(dom.degrees, group)
        rows[:, dom.index["Z"]] = dom.deficiency[k]
        return rows

    use = (dom.cut == -99) | (dom.cut > m)
    names = [x for x, keep in zip(dom.names, use) if keep]
    sizes = [dom.first, int(allowed[dom.first:dom.final].sum()),
             int(allowed[dom.final:].sum()), len(idle), cap+1, cap+1]
    edges = np.r_[0, np.cumsum(sizes)]
    group = np.repeat(np.arange(6), sizes)
    base = np.vstack((active, off, terminal(dom.idle), terminal(dom.tag)))[:, use]
    extra = np.zeros((len(base), cap), dtype=int)
    r = np.arange(1, cap+1)[None, :]
    extra[edges[3]:edges[4]] = -np.maximum(0, 2*r-width[:, None])
    extra[edges[4]:edges[5]] = np.maximum(0, r-dom.degrees[:, None])
    counts, rhs = dom.counts[ci], dom.rhs[ci, use]
    prices = shortlist_prices(np.column_stack((base, extra)), np.r_[rhs, np.zeros(cap)],
                              counts, names, sizes)
    values = base @ prices
    best = np.maximum.reduceat(values, edges[:-1])
    delta = best[group]-values
    # Both sides receive the same degree at a given inactive vertex.
    # Keep the surviving inactive load and the initial width as bounds.
    pairs = np.array([(j, d) for j, (z, b, a, q) in enumerate(idle)
                      for d in range(b-a+(z-q+1)//2, b+z//2+1)])
    pair_price = values[edges[3]+pairs[:, 0]] + 2*values[edges[4]+pairs[:, 1]]
    j, d = pairs[pair_price.max()-pair_price <= radius].T
    active_ix = np.flatnonzero((group < 3) & (delta <= radius))
    tags = np.flatnonzero(delta[edges[5]:] <= radius)
    roles = np.r_[group[active_ix], np.full(len(j), 3), np.full(len(tags), 4)]
    matrix = np.vstack((base[active_ix], base[edges[3]+j]+2*base[edges[4]+d],
                        2*base[edges[5]+tags]))
    data = np.vstack((labels[active_ix], np.c_[idle[j], np.zeros((len(j), 2), dtype=int), d],
                      np.c_[np.zeros((len(tags), 6), dtype=int), tags]))
    return matrix, data, roles, counts, rhs, names


def integer_solution(A, rhs, equal, ub, solver, seconds):
    if solver == "highs":
        constraints = LinearConstraint(A, rhs, np.where(equal, rhs, np.inf))
        result = milp(np.zeros(len(ub)), integrality=1, constraints=constraints,
                      options={"time_limit": seconds})
        if result.x is not None:
            return np.rint(result.x).astype(int)
    elif solver == "cp":
        from ortools.sat.python import cp_model
        model = cp_model.CpModel()
        cols = [model.new_int_var(0, int(x), str(j)) for j, x in enumerate(ub)]
        for row, target, eq in zip(A, rhs, equal):
            dot = cp_model.LinearExpr.weighted_sum(cols, row.tolist())
            model.add(dot == int(target) if eq else dot >= int(target))
        cp = cp_model.CpSolver()
        cp.parameters.num_workers = 1
        cp.parameters.max_time_in_seconds = seconds
        cp.parameters.linearization_level = 2
        cp.parameters.cp_model_probing_level = 0
        cp.parameters.cut_level = 1
        if cp.solve(model) in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return np.array([cp.value(x) for x in cols])
    elif solver == "scip":
        from pyscipopt import Model, quicksum
        model = Model()
        model.hideOutput()
        model.setRealParam("limits/time", seconds)
        model.setIntParam("limits/solutions", 1)
        cols = [model.addVar(vtype="I", lb=0, ub=float(x)) for x in ub]
        for row, target, eq in zip(A, rhs, equal):
            dot = quicksum(int(row[j])*cols[j] for j in np.flatnonzero(row))
            model.addCons(dot == int(target) if eq else dot >= int(target))
        model.optimize()
        if model.getNSols():
            return np.array([round(model.getVal(x)) for x in cols])
    raise ArithmeticError("No assignment found in this attempt")


def search(n, radius, score, solver, seconds, denominator=1):
    cap, s, k, m = (20, 70, 26, -18) if n < 162 else (21, 94, 35, -20)
    mat, data, roles, counts, target, names = candidates(Domain(cap, n), s, k, m, radius)
    z, b, a, q, e, B, d = data.T
    parity = np.array([a*(roles < 3), q*(roles < 3), (b-a)*(roles == 3),
                       (z-q)*(roles == 3), d])
    initial = 3*(q-8)+2*b-2*(cap-8)
    current = 3*e+2*B-2*(cap-8)
    take = np.flatnonzero((roles >= 3) | (initial <= score))
    first = ((roles == 1) & (current == score)).astype(int)
    upper = np.c_[np.eye(5, dtype=int)[roles], mat, first][take].T
    A = np.block([[upper, np.zeros((len(upper), 5), dtype=int)],
                  [parity[:, take], -2*np.eye(5, dtype=int)]])
    rhs = np.r_[counts[:4], counts[-1]//2, target, 1, np.zeros(5, dtype=int)]
    # Counts and target inequalities scale. One copy of a first
    # maximum still suffices for a positive weight at that score.
    rhs[:-6] *= denominator
    equal = np.r_[np.ones(5, dtype=bool), [x in SIGNED for x in names], False, np.ones(5, dtype=bool)]
    ub = np.r_[rhs[roles[take]], np.full(5, 5000*denominator)]
    x = integer_solution(A, rhs, equal, ub, solver, seconds)
    sums = A.astype(object) @ x.astype(object)
    if (x < 0).any() or (sums < rhs).any() or (sums[equal] != rhs[equal]).any():
        raise ArithmeticError("Invalid integer solution")
    labels = ["stay", "pre", "last", "idle", "d1"]
    rows = [(int(y), labels[roles[i]], data[i].tolist()) for i, y in zip(take, x) if y]
    check(cap, n, expand(rows), denominator, denominator == 1)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=SETTINGS)
    parser.add_argument("output", type=Path)
    parser.add_argument("--solver", choices=["highs", "cp", "scip"])
    parser.add_argument("--score", type=int)
    parser.add_argument("--radius", type=float)
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--denominator", type=int, help="defaults to 4 at order 178 and 1 elsewhere")
    args = parser.parse_args()
    if args.denominator is not None and args.denominator < 1:
        parser.error("the denominator must be positive")
    den = args.denominator or (4 if args.order == 178 else 1)
    radius, score, solver = SETTINGS[args.order]
    result = search(args.order, args.radius or radius, score if args.score is None else args.score,
                    args.solver or solver, args.seconds, den)
    with args.output.open("x") as output:
        json.dump(dict(order=args.order, denominator=den, rows=result), output)
        output.write("\n")
