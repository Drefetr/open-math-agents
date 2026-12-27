"""Find a weighted assignment at one obstruction cell with paired degrees.

By default only the active degree pairs change. An optional LP can shortlist
new host types. No solver result is used as a proof.
"""
import argparse
from pathlib import Path
import json

import numpy as np

from replay import Domain
from Cap20Research.replay import SIGNED, types
from check_profiles import ROOT, Z, attach, joint_check, read

ROLES = ("stay", "pre", "last", "idle")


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
    from scipy.optimize import linprog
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


def joint_columns(hosts, terminal, radius):
    """Shortlist ordered pairs jointly with the host, including odd widths."""
    l, r = np.indices((len(terminal), len(terminal))).reshape(2, -1)
    costs = terminal[l] + terminal[r]
    sums = l+r
    z, b, a, q = hosts[:, :4].T
    lo = 2*(b-a)+z-q
    hi = z+2*b

    def blocks():
        for start in range(0, len(hosts), 256):
            ix = np.arange(start, min(len(hosts), start+256))
            ok = (lo[ix, None] <= sums) & (sums <= hi[ix, None])
            yield ix, np.where(ok, hosts[ix, 4, None] + costs, -np.inf)

    best = max(scores.max() for _, scores in blocks())
    for ix, scores in blocks():
        i, j = np.nonzero(scores >= best-radius)
        if len(i):
            yield ix[i], l[j], r[j]


def candidates(dom, s, k, m, radius, archived=None):
    cap = dom.cap
    ci = dom.cells.index((s, k))
    live = [tuple(x[1:]) for x in types(cap) if x[0]]
    idle = np.array([x[1:] for x in types(cap) if not x[0]], dtype=int)
    choices = [x+(e, B) for x in live for e in range(x[3]-7)
               for B in range(x[1]-x[2], x[1]+1)]
    allowed = np.r_[np.ones(dom.first, dtype=bool), dom.score[dom.first:dom.final] >= m,
                    dom.score[dom.final:] <= m]
    labels = np.array([x+(0, 0) for x in live]+choices*2)[allowed]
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
    counts, rhs = dom.counts[ci], dom.rhs[ci, use]
    host_data = np.vstack((labels, np.c_[idle, np.zeros((len(idle), 2), dtype=int)]))
    if archived is None:
        # Only a heuristic for choosing hosts. The integer model below
        # enforces both pointwise bounds, even for unequal degrees.
        extra = np.zeros((len(base), 2*cap), dtype=int)
        r = np.arange(1, cap+1)[None, :]
        for host, side, start in [(0, 5, 0), (3, 4, cap)]:
            rows = slice(edges[host], edges[host+1])
            width = host_data[rows, 0]+2*host_data[rows, 1]
            extra[rows, start:start+cap] = -np.maximum(0, 2*r-width[:, None])
            extra[edges[side]:edges[side+1], start:start+cap] = np.maximum(0, r-dom.degrees[:, None])
        prices = shortlist_prices(np.column_stack((base, extra)), np.r_[rhs, np.zeros(2*cap)],
                                  counts, names, sizes)
        values = base @ prices
        available = np.arange(len(host_data))
    else:
        # No LP. Keep exactly the archived host types, dropping all old degrees.
        keys = {(ROLES.index(role), tuple(x[:6])) for _, role, x in archived if role in ROLES}
        available = np.array([i for i, x in enumerate(host_data) if (group[i], tuple(x)) in keys])
        assert len(available) == len(keys)
        values = np.zeros(len(base))
    matrices, data, groups = [], [], []
    for g in range(4):
        ix = available[group[available] == g]
        if g in (1, 2):
            chosen = ix[values[ix].max()-values[ix] <= radius]
            matrices.append(base[chosen])
            data.append(np.c_[host_data[chosen], np.zeros((len(chosen), 2), dtype=int)])
            groups.append(group[chosen])
            continue
        start = edges[5 if g == 0 else 4]
        hosts = np.c_[host_data[ix, :4], values[ix]]
        for j, l, r in joint_columns(hosts, values[start:start+cap+1], radius):
            chosen = ix[j]
            matrices.append(base[chosen] + base[start+l] + base[start+r])
            data.append(np.c_[host_data[chosen], l, r])
            groups.append(group[chosen])
    return np.vstack(matrices), np.vstack(data), np.concatenate(groups), counts[:4], rhs, names


def integer_solution(A, rhs, equal, ub, solver, seconds):
    x = propose(A, rhs, equal, ub, solver, seconds)
    sums = A.astype(object) @ x.astype(object)
    if (x < 0).any() or (x > ub).any() or (sums < rhs).any() or (sums[equal] != rhs[equal]).any():
        raise ArithmeticError("Invalid integer solution")
    return x


def propose(A, rhs, equal, ub, solver, seconds):
    if solver == "highs":
        from scipy.optimize import Bounds, LinearConstraint, milp
        constraints = LinearConstraint(A, rhs, np.where(equal, rhs, np.inf))
        result = milp(np.zeros(len(ub)), integrality=1, bounds=Bounds(0, ub), constraints=constraints,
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


def restrict_degrees(n, data, roles):
    """Optional smaller proposal sets used to find the three reweightings."""
    z, b, _, _, _, _, left, right = data.T
    stay, idle = roles == 0, roles == 3
    if n == 178:
        limit = (z+2*b)//2
        return ((left == right)
                & (~stay | ((left >= np.minimum(limit, 14)) & (left <= 15)))
                & (~idle | ((left >= np.minimum(limit, 16)) & (left <= 17))))
    difference = 1 if n == 161 else 0
    return ((abs(left-right) <= difference*stay)
            & (~stay | ((left >= 8) & (right >= 8) & (left <= 16) & (right <= 16)))
            & (~idle | ((left >= 10) & (left <= 19))))


def search(n, radius, score, solver, seconds, denominator=1, hosts="fixed", restrict=False):
    cap, s, k, m = (20, 70, 26, -18) if n < 162 else (21, 94, 35, -20)
    if hosts == "fixed":
        return retag(n, cap, k, solver, seconds, denominator)
    if hosts not in ("reweight", "shortlist"):
        raise ValueError("Unknown host selection")
    archive = archived_rows(n, cap) if hosts == "reweight" else None
    dom = Domain(cap, n)
    mat, data, roles, counts, target, names = candidates(dom, s, k, m, radius, archive)
    z, b, a, q, e, B, left, right = data.T
    parity = np.array([a*(roles < 3), q*(roles < 3), (b-a)*(roles == 3),
                       (z-q)*(roles == 3), left, right])
    initial = 3*(q-8)+2*b-2*(cap-8)
    eligible = (roles == 3) | (initial <= score)
    if restrict:
        eligible &= restrict_degrees(n, data, roles)
    take = np.flatnonzero(eligible)
    first = ((roles == 1) & (initial == score) & (e == q-8) & (B == b)).astype(int)
    side = dom.deficiency[k, data[:, 6:]] * ((roles == 0) | (roles == 3))[:, None]
    upper = np.c_[np.eye(4, dtype=int)[roles], mat, side, first][take].T
    p = len(parity)
    A = np.block([[upper, np.zeros((len(upper), p), dtype=int)],
                  [parity[:, take], -2*np.eye(p, dtype=int)]])
    rhs = np.r_[counts*denominator, target*denominator, 0, 0, 1, np.zeros(p, dtype=int)]
    equal = np.r_[np.ones(4, dtype=bool), [x in SIGNED for x in names],
                  False, False, False, np.ones(p, dtype=bool)]
    ub = np.r_[rhs[roles[take]], np.full(p, n*cap*denominator)]
    x = integer_solution(A, rhs, equal, ub, solver, seconds)
    rows = [(int(y), ROLES[roles[i]], data[i].tolist()) for i, y in zip(take, x) if y]
    joint_check(cap, n, rows, denominator)
    return rows


def archived_rows(n, cap):
    return list(read(ROOT / f"lean/Paired{cap}.lean", f"pairs{n}"))


def retag(n, cap, k, solver, seconds, denominator):
    """Keep the archived host counts and inactive degrees. No prices are needed."""
    if denominator != (4 if n == 178 else 1):
        raise ValueError("Fixed rows require their archived denominator")
    archive = archived_rows(n, cap)
    live = [(c, x) for c, role, x in archive if role == "stay"]
    score = [-Z(cap, n-1-k, d) for d in range(cap+1)]
    idle = sum(c*x[-1] for c, g, x in archive if g == "idle")
    comparison = sum(c*score[x[-1]] for c, g, x in archive if g == "idle")
    paid = sum(c*(z+2*b-(16+2*e+4*B if role in ("pre", "last") else 0))
               for c, role, (z, b, a, q, e, B, d) in archive if role in ROLES)
    choices = [(i, l, r) for i, (_, (z, b, a, q, *_)) in enumerate(live)
               for l in range(cap+1) for r in range(cap+1) if 2*(b-a)+z-q <= l+r <= z+2*b]
    i, l, r = np.array(choices).T
    amounts = np.array([c for c, _ in live])
    # Two independent even side sums and comparison tests, one joint degree budget.
    count = np.eye(len(live), dtype=int)[i].T
    sides = np.stack([l, r])
    upper = np.vstack((count, -l-r, np.array(score)[sides]))
    A = np.block([[upper, np.zeros((len(upper), 2), dtype=int)],
                  [sides, -2*np.eye(2, dtype=int)]])
    rhs = np.r_[amounts, 2*idle-paid, -comparison, -comparison, -idle, -idle]
    equal = np.r_[np.ones(len(live), dtype=bool), False, False, False, True, True]
    ub = np.r_[amounts[i], np.full(2, n*cap*denominator)]
    x = integer_solution(A, rhs, equal, ub, solver, seconds)
    result = attach(archive, [(int(y), *a) for y, a in zip(x, choices) if y])
    joint_check(cap, n, result, denominator)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=SETTINGS)
    parser.add_argument("output", type=Path)
    parser.add_argument("--hosts", choices=["fixed", "reweight", "shortlist"], default="fixed",
                        help="change only the tags, reweight archived hosts, or shortlist new hosts by LP")
    parser.add_argument("--restrict-degrees", action="store_true",
                        help="use the smaller degree ranges from the reweighting experiments")
    parser.add_argument("--solver", choices=["highs", "cp", "scip"])
    parser.add_argument("--score", type=int)
    parser.add_argument("--radius", type=float)
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--denominator", type=int, help="at 178 use 4 for fixed hosts and 3 otherwise, default to 1 elsewhere")
    args = parser.parse_args()
    if args.denominator is not None and args.denominator < 1:
        parser.error("the denominator must be positive")
    if args.hosts == "fixed" and (args.restrict_degrees or args.score is not None):
        parser.error("fixed hosts already specify the initial score and allow all tagged pairs")
    if args.radius is not None and args.hosts != "shortlist":
        parser.error("the radius only applies to the LP shortlist")
    default = 4 if args.hosts == "fixed" else 3
    den = args.denominator or (default if args.order == 178 else 1)
    radius, score, solver = SETTINGS[args.order]
    if args.radius is not None and (args.radius < 0 or not np.isfinite(args.radius)):
        parser.error("invalid radius")
    if args.hosts == "fixed":
        solver = "highs"
    elif args.hosts == "reweight" and args.order in (176, 178):
        solver = "scip"
    result = search(args.order, radius if args.radius is None else args.radius,
                    score if args.score is None else args.score, args.solver or solver,
                    args.seconds, den, args.hosts, args.restrict_degrees)
    with args.output.open("x") as output:
        json.dump(dict(order=args.order, denominator=den, rows=result), output)
        output.write("\n")
