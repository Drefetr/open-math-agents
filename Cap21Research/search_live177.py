"""Optional search at the single order-177 obstruction cell.

Reuse the original shortlist and add loss and live labels before choosing
multiplicities. No new direction search is needed.
"""
import argparse
import json
from pathlib import Path

import numpy as np

from live177 import (CELL, DEN, HEIGHT, archived, client_counts, component_counts,
                     excess_score, exit_counts,
                     incidence_score, intrinsic_counts, link_score, verify)
from paired_search import ROLES, SIGNED, integer_solution
from search177 import PairedDomain, shortlist

SCORE = 6

# Optional proposals (survivors, excess, tens, contacts to tens, contacts to eights).
EXCESS_PATTERNS = {
    "six": [19, 22, 6, 5, 1],
    "slack": [19, 24, 6, 5, 1],
    "next": [20, 20, 6, 5, 1],
    "high": [19, 30, 11, 6, 0],
}


def candidates(g):
    mat, data, roles = shortlist(g)
    m, b, a, q = data[:, :4].T
    initial = 3*(q-8)+2*b-2*g.width
    # Expand each survivor row over all possible bare losses.
    choices = [(i, loss) for i in range(len(data)) if roles[i] == 3 or initial[i] <= SCORE
               for loss in range(a[i]+1 if roles[i] == 0 else 1)]
    ix, loss = np.array(choices).T
    m, b, _, q, _, _, left, right = data[ix].T
    w = left+right-m+q-2*(b-loss)
    keep = (roles[ix] != 0) | ((w >= 0) & (w <= q) & (np.minimum(left, right) >= b-loss))
    ix, loss, w = ix[keep], loss[keep], w[keep]
    bare = data[ix, 1]-loss
    # Every surviving pair may be non-live. Live pairs also choose their
    # contact with the last vertex and their excess immediately before it.
    labels = [(i, 0, 0, 0) for i in range(len(ix))]
    for link in (0, 1):
        for extra in range(HEIGHT//3+1):
            take = ((roles[ix] == 0) & (3*extra+2*bare <= HEIGHT)
                    & (8+extra <= w+link) & (w+link <= data[ix, 3]))
            labels.extend((i, 1, link, extra) for i in np.flatnonzero(take))
    i, live, link, extra = np.array(labels).T
    rows = ix[i]
    return mat[rows], data[rows], roles[rows], loss[i], live, link, extra


def reweight_pool():
    """Distinct labelled rows from the five earlier proposals, without weights."""
    sources = [("Component177", ("Component177", "ComponentSix177", "ComponentHigh177")),
               ("Exits177", ("Outside177", "EndpointSix177"))]
    return {(r, *d, *u) for src, names in sources for name in names
            for _, r, d, u in archived(src, name)}


def build_matrix(intrinsic, clients, seed, link_cut, fixed, incidence, excess, pattern,
                 thresholds, exits, crossings, nine=False, stage=False, layer_thresholds=(),
                 domain=candidates, aggregate=False):
    g = PairedDomain(21, 177)
    s, k, peak = CELL
    ci = g.cells.index((s, k))
    mat, data, roles, loss, live, link, extra = domain(g)
    print("Candidate counts", np.bincount(roles), flush=True)
    use = (g.cut == -99) | (g.cut > peak)
    m, b, a, q, e, B, left, right = data.T
    parity = np.array([a*(roles < 3), q*(roles < 3), (b-a)*(roles == 3),
                       (m-q)*(roles == 3), left, right])
    initial = 3*(q-8)+2*b-2*g.width
    first = ((roles == 1) & (initial == SCORE) & (e == q-8) & (B == b)).astype(int)
    side = g.deficiency[k, data[:, 6:]] * ((roles == 0) | (roles == 3))[:, None]
    # The shortlist has already subtracted twice the exterior marked count.
    w = left+right-m+q-2*(b-loss)
    # Each component bound uses the original slack, before paying for
    # seven-neighbour deficits. Both inequalities must hold on the same rows.
    slack2 = mat[:, g.index["paid"]].copy()
    assert g.rhs[ci, g.index["paid"]] == 0
    mat[:, g.index["paid"]] -= 2*np.maximum(0, 7-w)*(roles == 0)
    mat[:, g.index["bare"]] -= loss
    contacts = (8+e)*(roles == 2)-link
    energy = extra+e*(roles == 2)
    bounds, columns = [], []
    if clients or seed or link_cut:
        # Price the branch-free bounds, with one last vertex per copy.
        last = e*(roles == 2)
        tens = (extra == 2).astype(int)+(last == 2).astype(int)
        bounds = [59, 23, 41]
        columns = [2*energy+live, link*(extra == 2)+live+4*last,
                   tens+2*live+3*last-link*(extra == 0)]
        if link_cut:
            bounds.append(65)
            columns.append(2*tens+3*live+8*last-link*(extra == 0))
        if incidence:
            bounds.append(incidence)
            columns.append(energy+12*tens+16*live)
        if excess:
            bounds.append(60)
            columns.append(energy+2*live)
        if thresholds:
            light = (q == 8) & (roles == 0) & (live == 0)
            lost = light*(8-w)
            boundary = ((roles == 0) & ~light)*(w+link-8*live-extra)
            if exits:
                bounds.append(0)
                columns.append(2*(6*light+boundary-9*lost)+10*slack2)
                # M=0 is automatic, and M>21 only increases the cost.
                # Replay all 24 thresholds exactly on the proposal below.
                for t in range(1, 22):
                    overflow = ((roles == 1) | (roles == 2))*np.maximum(0, 8+e-t)
                    bounds.append(0)
                    # The strongest crossing constraint implies the weaker ones.
                    columns.append(2*(t*boundary+crossings*(overflow-lost)) + (t+crossings)*slack2)
            if nine:
                # Rowwise minimum over both choices on each nonlive row.
                # As for the crossing cuts, 22 and 23 are replayed separately.
                gone = (roles == 1) | (roles == 2)
                for t in range(5, 22):
                    deleted = gone*(5*np.maximum(0, 8+e-t)+t*np.maximum(0, e-11))
                    outside = t*(w+link-8*live-extra)
                    inside = t*(q-8)-5*(q-w)
                    cost = np.where(live == 0, np.minimum(inside, outside), outside)
                    bounds.append(0)
                    columns.append(2*((roles == 0)*cost+deleted) + (t+5)*slack2)
            for t in thresholds:
                coeff = t*(19-t)
                overflow = ((roles == 1) | (roles == 2))*np.maximum(0, 8+e-t)
                bounds.append(0)
                columns.append(2*(t*light+coeff*boundary+19*overflow-19*lost) + (19+coeff)*slack2)
        if fixed:
            # Proposal only. Fix the live histogram and last contacts.
            if pattern:
                bounds += EXCESS_PATTERNS[pattern]
            else:
                bounds += [19, 20, 6, 5, 2] if incidence else [19, 20, 4, 4, 0]
            columns += [live, energy, tens, link*(extra == 2), link*(extra == 0)]
        if seed:
            # Reproduce the first proposal. Check the tighter bound below.
            bounds[-1] = 60
            columns[-1] = tens+3*live+12*last-link*(extra == 0)
    elif intrinsic:
        # Proposal filters used for Sharp177 before the client refinement.
        bounds = [20, 4, 5]
        columns = [energy, link*(extra == 2), (extra == 2).astype(int)]
    upper = np.column_stack([np.eye(4, dtype=int)[roles], mat[:, use], side, live,
                             contacts, energy, *columns, first]).T
    p = len(parity)
    A = np.block([[upper, np.zeros((len(upper), p), dtype=int)],
                  [parity, -2*np.eye(p, dtype=int)]])
    rhs = np.r_[DEN*g.counts[ci, :4], DEN*g.rhs[ci, use], 0, 0, DEN*(g.q-1),
                0, DEN*g.beta, np.array(bounds, dtype=int)*DEN, 1, np.zeros(p, int)]
    equal = np.r_[np.ones(4, bool), [x in (SIGNED | {"bare"}) for x in np.array(g.names)[use]],
                  False, False, False, True, False, np.zeros(len(bounds), bool), False, np.ones(p, bool)]
    ub = np.r_[rhs[roles], np.full(p, DEN*g.order*g.cap)]
    if fixed:
        # Last five proposal rows precede the first-step and parity rows.
        equal[-p-6:-p-1] = True
        ub[np.flatnonzero((roles == 2) & (m != 18))] = 0
    if stage:
        # On a nonlive row the minimising choice is g ≤ 8. It implies
        # the q ≤ 9 test, which is also replayed on the exact solution.
        cost = np.where(live == 0, np.minimum(9*w-66, w), w+link-8-extra)
        row = 2*(roles == 0)*cost + 10*slack2
        A = np.vstack((np.r_[row, np.zeros(p, int)], A))
        rhs, equal = np.r_[0, rhs], np.r_[False, equal]
    if layer_thresholds:
        # Seek a profile satisfying BOTH branches independently. These
        # rows use the same q = 8 selection as the component bounds.
        assert stage and nine and exits
        split_rows = [2*(boundary + gone*np.maximum(0, e-11)) + slack2]
        targets = [30]
        for t in layer_thresholds:
            split_rows.append(2*(gone*np.maximum(0, 8+e-t)-lost) + slack2)
            targets.append(-4*t)
        block = np.column_stack((split_rows, np.zeros((len(targets), p), int)))
        A = np.vstack((block, A))
        rhs = np.r_[DEN*np.array(targets), rhs]
        equal = np.r_[np.zeros(len(targets), bool), equal]
    if aggregate:
        # Keep only total comparison credit in the symmetrised LP.
        # Parity and first-step presence return in the exact profile checks.
        end = len(rhs)-p-1
        live_row = end-len(bounds)-3
        assert np.array_equal(A[live_row, :-p], live)
        assert np.array_equal(A[live_row-2:live_row, :-p], side.T)
        use = np.r_[0:live_row-2, live_row:end]
        return A[use, :-p], rhs[use], equal[use], slack2, roles, data, np.c_[loss, live, link, extra]
    return A, rhs, equal, ub, roles, data, np.c_[loss, live, link, extra]


def search(seconds, intrinsic=False, clients=False, seed=False, link_cut=False, fixed=False,
           incidence=0, excess=False, pattern=None, thresholds=(), exits=False, reweight=False, five=False):
    exits = exits or five
    crossings = 5 if five else 4
    if exits:
        thresholds = range(1, 20)
    if excess or pattern or thresholds:
        excess = True
        incidence = 386
        fixed = pattern is not None
    link_cut = link_cut or fixed or incidence > 0
    A, rhs, equal, ub, roles, data, labels = build_matrix(
        intrinsic, clients, seed, link_cut, fixed, incidence, excess, pattern, thresholds, exits, crossings)
    p = len(ub)-len(roles)
    live = labels[:, 1]
    if reweight:
        pool = reweight_pool()
        for i, (r, d, u) in enumerate(zip(roles, data, labels)):
            if (ROLES[r], *d, *u) not in pool:
                ub[i] = 0
        print("Available host and label combinations", np.count_nonzero(ub[:-p]), flush=True)
    if fixed and incidence:
        # Use whole vertices for every live survivor label. All non-live
        # rows and the six parity variables remain in numerator units.
        unit = np.r_[1+(DEN-1)*live, np.ones(p, int)]
        x = unit * integer_solution(A*unit, rhs, equal, ub//unit, "highs", seconds)
    else:
        x = integer_solution(A, rhs, equal, ub, "highs", seconds)
    result = [(int(y), ROLES[r], d.tolist(), u.tolist())
              for y, r, d, u in zip(x, roles, data, labels) if y]
    print(verify(result))
    if intrinsic or clients or seed or link_cut:
        degrees, links, report = intrinsic_counts(result)
        assert report[4] >= 60*DEN and report[5] >= 23*DEN
        print("Degree counts", degrees, "contacts", links, "intrinsic report", report)
    if clients or seed or link_cut:
        left, right = client_counts(result)
        assert left >= right
        print("Client bound", left, "of", right)
    if link_cut:
        score = link_score(result)
        assert score >= 65*DEN
        print("Link bound", score, "of", 65*DEN)
    if incidence:
        score = incidence_score(result)
        assert score >= incidence*DEN
        print("Incidence bound", score, "of", incidence*DEN)
    if excess:
        score = excess_score(result)
        assert score >= 60*DEN
        print("Excess bound", score, "of", 60*DEN)
    for t in thresholds:
        _, lhs, rhs = component_counts(result, t)
        assert lhs <= rhs
        print(f"Component M={t}, {lhs} ≤ {rhs}")
    if exits:
        _, lhs, rhs = component_counts(result, 0)
        assert lhs <= rhs
        for t in range(24):
            tests = exit_counts(result, t, crossings)
            assert all(lhs <= rhs for lhs, rhs in tests)
            print(f"{crossings} crossings M={t}, {tests[-1][0]} ≤ {tests[-1][1]}")
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seconds", type=int, default=180)
    parser.add_argument("--reweight", action="store_true",
                        help="use the five earlier host and label pools for a crossing search")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--five", action="store_true", help="include all five-crossing cuts")
    mode.add_argument("--five-fixed", choices=EXCESS_PATTERNS,
                      help="include five crossings and require an integral live pattern")
    mode.add_argument("--exits", action="store_true", help="include links and four crossings")
    mode.add_argument("--exits-fixed", choices=EXCESS_PATTERNS,
                      help="add the exit cuts and require an integral live pattern")
    mode.add_argument("--component14", action="store_true", help="add the M=14 component cut")
    mode.add_argument("--components", action="store_true", help="add all component cuts")
    mode.add_argument("--components-fixed", choices=EXCESS_PATTERNS,
                      help="add all component cuts and require an integral live pattern")
    mode.add_argument("--excess", action="store_true", help="add target 60 to all earlier bounds")
    mode.add_argument("--excess-fixed", choices=EXCESS_PATTERNS,
                      help="also require a fixed live pattern with integral label weights")
    mode.add_argument("--incidence", action="store_true", help="include the target-384 incidence bound")
    mode.add_argument("--incidence-sharp", action="store_true", help="raise the incidence target to 386")
    mode.add_argument("--incidence-fixed", action="store_true",
                      help="use target 386 with six tens, integral live labels and one last host")
    mode.add_argument("--link-fixed", action="store_true",
                      help="search with a fixed live histogram and one last host type")
    mode.add_argument("--link", action="store_true",
                      help="include the link bound and all earlier cuts")
    mode.add_argument("--clients", action="store_true",
                      help="include the effective-client bound and both intrinsic bounds")
    mode.add_argument("--client-seed", action="store_true",
                      help="repeat the first proposal and test it against the tighter client bound")
    mode.add_argument("--intrinsic", action="store_true",
                      help="seek a profile meeting the density and four-tens conditions")
    args = parser.parse_args()
    five = args.five or args.five_fixed is not None
    exits = args.exits or args.exits_fixed is not None or five
    if args.reweight and not exits:
        parser.error("--reweight requires an exit or five-crossing search")
    target = 386 if args.incidence_sharp or args.incidence_fixed else 384 if args.incidence else 0
    thresholds = (14,) if args.component14 else ()
    if args.components or args.components_fixed:
        # M=0 adds no restriction. Check it exactly on the returned profile.
        thresholds = range(1, 20)
    result = search(args.seconds, args.intrinsic, args.clients, args.client_seed, args.link,
                    args.link_fixed or args.incidence_fixed, target, args.excess,
                    args.excess_fixed or args.components_fixed or args.exits_fixed or args.five_fixed,
                    thresholds, exits, args.reweight, five)
    if args.components or args.components_fixed:
        _, lhs, rhs = component_counts(result, 0)
        assert lhs <= rhs
    with args.output.open("x") as out:
        json.dump(result, out)
