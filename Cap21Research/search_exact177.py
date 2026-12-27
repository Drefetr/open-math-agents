"""Full host-domain exploration of the coupled count grid at (94,35,-20).

Use column generation for the continuous screen. Only the integer replay
and the Lean witness certify feasibility. No numerical exclusion is a proof.
"""
import argparse
import json
from pathlib import Path

import numpy as np

from live177 import CELL, DEN, HEIGHT, archived, check_stage, split_counts, stage_counts
from paired_search import ROLES, types
from search_live177 import build_matrix


def full_domain(g):
    """Use every valid host, deletion state, survivor loss and live label.

    Symmetrise the two sides in the LP. With total degree fixed, the only
    varying aggregate is the sum of the two comparison credits, which is
    maximised over ALL ordered pairs. Both orientations can be used equally.
    The joint profile format has a single repeated degree on idle hosts.
    """
    s, k, peak = CELL
    assert (g.cap, g.order) == (21, 177)
    base = np.array(list(types(g.cap)))
    live, idle = (base[base[:, 0] == b, 1:] for b in (1, 0))
    active = g.A.copy()
    active[:, g.index["paid"]] -= 2*g.marked
    active[:g.first, g.index["reserve"]] = 2*g.exterior <= HEIGHT
    off = g.I.copy()
    off[:, g.index["G"]], off[:, g.index["H"]] = g.G[s], g.H[s]

    def terminal(coeff):
        a = np.outer(g.degrees, coeff)
        a[:, g.index["Z"]] = g.deficiency[k]
        return a

    tag, untagged = terminal(g.tag), terminal(g.idle)
    left, right = np.indices((g.cap+1, g.cap+1)).reshape(2, -1)
    total = left + right
    score = g.deficiency[k, left] + g.deficiency[k, right]
    best = np.array([np.argmax(np.where(total == t, score, -np.inf))
                     for t in range(2*g.cap+1)])
    i, loss, marked = np.array([(i, x, w) for i, (_, _, a, q) in enumerate(live)
                                for x in range(a+1) for w in range(q+1)]).T
    m, b, _, q = live[i].T
    bare = b-loss
    degrees = m-q+2*bare+marked
    labels = [(idx, 0, 0, 0) for idx in range(len(i))]
    for j in (0, 1):
        for h in range(HEIGHT//3+1):
            ok = (3*h+2*bare <= HEIGHT) & (8+h <= marked+j) & (marked+j <= q)
            labels.extend((idx, 1, j, h) for idx in np.flatnonzero(ok))
    ii, v, j, h = np.array(labels).T
    selected = i[ii]
    pair = best[degrees[ii]]
    l, r = left[pair], right[pair]
    mat = [active[selected]+tag[l]+tag[r]]
    data = [np.c_[live[selected], np.zeros((len(l), 2), int), l, r]]
    choices = np.array([(*x, e, B, 0, 0) for x in live for e in range(x[3]-7)
                        for B in range(x[1]-x[2], x[1]+1)])
    for start, on in ((g.first, g.score[g.first:g.final] >= peak),
                      (g.final, g.score[g.final:] <= peak)):
        mat.append(active[start:start+len(choices)][on])
        data.append(choices[on])
    m, b, a, q = idle.T
    i0, d = np.nonzero((2*g.degrees >= (m-q+2*(b-a))[:, None]) &
                       (2*g.degrees <= (m+2*b)[:, None]))
    mat.append(off[i0]+2*untagged[d])
    data.append(np.c_[idle[i0], np.zeros((len(d), 2), int), d, d])
    roles = np.repeat(np.arange(4), list(map(len, data)))
    pad = len(roles)-len(ii)
    return (np.vstack(mat), np.vstack(data), roles,
            *(np.pad(x, (0, pad)) for x in (loss[ii], v, j, h)))


def exact_matrix():
    """Continuous host weights. Drop parity, first-step presence and
    individual side checks in the screen. Restore them for witnesses.
    """
    A, rhs, eq, slack, roles, data, labels = build_matrix(
        False, False, False, True, False, 386, True, None, range(1, 20), True, 5,
        nine=True, stage=True, domain=full_domain, aggregate=True)
    assert not np.any(rhs % DEN)
    rows, ct = layer_rows(slack, roles, data, labels)
    return (np.vstack([rows, A]), np.r_[np.zeros(len(rows), int), rhs//DEN],
            np.r_[np.zeros(len(rows), bool), eq], ct,
            roles, data, labels)


def layer_rows(slack, roles, data, labels):
    m, b, _, q, e, _, left, right = data.T
    loss, v, j, h = labels.T
    g = left+right-m+q-2*(b-loss)
    gone = (roles == 1) | (roles == 2)
    penalty = gone*np.maximum(0, e-11)
    rows, target = [], []
    for select in (q == 8, g <= 8):
        on = select & (v == 0) & (roles == 0)
        F = on*(q-g)
        S = on*(q-8)
        B = (~on & (roles == 0))*(g+j-8*v-h)
        rows.append(2*(B+S+penalty)+slack)
        target.append(10)
        # The overflow vanishes for every M >= 21. Both contact
        # targets then decrease or stay constant at fixed counts.
        for t in range(22):
            over = gone*np.maximum(0, 8+e-t)
            rows.extend([2*(over+S-F)+slack, 2*(over+B+S+penalty-F)+2*slack])
            target.extend([-2*t, 10-2*t])
    return rows, np.array(target).reshape(2, -1)


CUTS = Path(__file__).with_name("layer_cuts177.json")
BANDS = (("BandZero177", 0, 18, 1562167773202896035118096),
         ("BandOne177", 1, 25, 3264707181610471095600),
         ("BandTwo177", 2, 32, 39192886818410125060848))
SMALL = (("Layers177", 3, 3, 10), ("Nested177", 3, 4, 12), ("Delay177", 2, 2, 64))


def layer_grid():
    return [(i, j) for j in range(CELL[1]+2) for i in range(j+1)]


def possible(rows, den, wide):
    """Evaluate all three inequalities and independently recover one d."""
    (_, f, b, z, _, p), _, _ = split_counts(rows, den)
    s = 0
    if wide:
        (_, f, b, s, z), _, _ = stage_counts(rows, den, True)
    assert z % 2 == 0 and s >= 0
    delta = z // 2
    gone = [(n, d[4]) for n, role, d, _ in rows if role in ("pre", "last")]
    assert all(0 <= e <= 13 for _, e in gone)
    overflow = [sum(n*max(0, 8+e-m) for n, e in gone) for m in range(22)]
    result = {}
    for count in range(CELL[1]+2):
        mass = den*count
        projected = (5*mass <= b+s+delta+p and
                     all(f <= m*mass+o+s+delta and
                         f <= (m-5)*mass+o+b+s+p+2*delta
                         for m, o in enumerate(overflow)))
        low = max(0, f-delta-min(m*mass+o for m, o in enumerate(overflow)))
        high = min(s, b+s+delta+p-5*mass)
        assert (low <= high) == projected
        if projected:
            result[count] = (low, high)
    return result


def witnesses():
    grid = layer_grid()
    accepted = set()
    for name, lo, hi, den in BANDS+SMALL:
        src = "LayerBands177" if name.startswith("Band") else "Layers177"
        rows = archived(src, name)
        check_stage(rows, den)
        q, g = (possible(rows, den, wide) for wide in (False, True))
        fits = {(i, j) for i, j in grid if i in q and j in g}
        assert {(i, j) for i, j in grid if lo <= i and j <= hi} <= fits
        if src == "Layers177":
            assert all(n % den == 0 for n, _, _, u in rows if u[1])
            assert [n for n, r, _, _ in rows if r == "last"] == [den]
            if name == "Delay177":
                assert g == {2: (18, 20)}
        accepted.update(fits)
        print(f"{name}, denominator {den}, counts {lo} through {hi}, {len(fits)} pairs.")
    assert accepted == {(i, j) for i, j in grid if j <= min(32, 18+7*i)}
    for name, den in (("Split177", 20), ("SplitWide177", 32), ("SplitFive177", 24)):
        assert not possible(archived("Split177", name), den, True)
    return accepted


def excluded(pack, cuts):
    """Evaluate sparse integer dual multipliers over every row of the LP.

    An equality may have either sign. All other multipliers are nonnegative.
    Bound all dot products before using int64. Each of the four group
    maxima is paid once per unit of group mass.
    """
    A, rhs, eq, ct, roles, _, _ = pack
    assert A.dtype == rhs.dtype == np.int64
    assert np.bincount(roles).tolist() == [135744, 23387, 5253, 82995]
    counts = [58, 35, 1, 83]
    assert rhs[ct.size+1:ct.size+5].tolist() == counts
    assert eq[ct.size+1:ct.size+5].all()
    grid = layer_grid()
    target = np.tile(rhs, (len(grid), 1))
    target[:, :ct.size] = np.hstack([np.array(grid)[:, a, None]*ct[a] for a in range(2)])
    result = set()
    for cut in cuts:
        assert all(type(i) is type(v) is int and 0 <= i < len(rhs)
                   and (eq[i] or v >= 0) for i, v in cut)
        idx, price = np.array(cut, dtype=np.int64).T
        block = A[idx]
        scale = sum(abs(v) for _, v in cut)
        assert max(abs(int(t)) for t in (block.min(), block.max(), target.min(), target.max())) * scale < 2**63
        values = price @ block
        upper = sum(n*int(values[roles == r].max()) for r, n in enumerate(counts))
        gaps = [int(cost)-upper for cost in target[:, idx] @ price]
        result.update(pair for pair, gap in zip(grid, gaps) if gap > 0)
        print("Strict exclusions", sum(gap > 0 for gap in gaps),
              "minimum positive gap", min(gap for gap in gaps if gap > 0))
    return result


def replay(pack, cuts):
    yes, no = witnesses(), excluded(pack, cuts)
    assert not yes & no and yes | no == set(layer_grid())
    assert (len(yes), len(no)) == (540, 163)
    print("177 integer layers, 703 coupled pairs, 540 witnessed, 163 excluded by integer replay.")


def reconstruct(sub, rhs, eq, first, roles, data, labels):
    """Recover exact rational multiplicities on the proposed basis."""
    from math import gcd, lcm
    from scipy.optimize import linprog
    from sympy import Matrix

    lp = linprog(-first.astype(int), A_ub=-sub[~eq], b_ub=-rhs[~eq],
                 A_eq=sub[eq], b_eq=rhs[eq], method="highs-ds")
    if not lp.success or lp.fun >= 0:
        raise RuntimeError(lp.message)
    ids = np.flatnonzero(lp.x > 1e-8)
    tight = abs(sub @ lp.x-rhs) < 1e-6
    weights = Matrix(sub[tight][:, ids].tolist()).gauss_jordan_solve(Matrix(rhs[tight].tolist()))[0]
    den = lcm(*(int(x.q) for x in weights))
    nums = [int(x*den) for x in weights]
    assert all(x > 0 for x in nums) and gcd(den, *nums) == 1
    rows = []
    for idx, n in zip(ids, nums):
        role = ROLES[roles[idx]]
        d, u = data[idx].tolist(), labels[idx].tolist()
        if d[6] == d[7]:
            rows.append((4*n, role, d, u))
        else:
            rows.extend([(2*n, role, d, u), (2*n, role, d[:6]+d[6:][::-1], u)])
    # Two copies for symmetry, another two for all parity constraints.
    check_stage(rows, 4*den)
    return rows, 4*den


def propose(pack):
    """Reconstruct the bands and the integer cuts from a common LP pool."""
    from scipy.optimize import linprog
    A, base, eq, ct, roles, data, labels = pack
    source = {(r, *a[:6], a[6]+a[7], *u)
              for name in ("Split177", "SplitWide177", "SplitFive177")
              for _, r, a, u in archived("Split177", name)}
    keep = np.array([(ROLES[r], *d[:6], d[6]+d[7], *u) in source
                     for r, d, u in zip(roles, data, labels)])
    offsets = np.r_[0, np.cumsum(np.bincount(roles))]
    bounds = np.arange(len(base)) < ct.size
    cuts = []

    def separate(i, j):
        # One artificial variable relaxes only the new count inequalities.
        rhs = base.copy()
        rhs[:ct.size] = (ct*np.array([[i], [j]])).ravel()
        for _ in range(300):
            cols = np.flatnonzero(keep)
            sub = np.column_stack((A[:, cols], bounds))
            lp = linprog(np.r_[np.zeros(len(cols)), 1], A_ub=-sub[~eq], b_ub=-rhs[~eq],
                         A_eq=sub[eq], b_eq=rhs[eq], method="highs-ds")
            if not lp.success or lp.fun < 1e-7:
                raise RuntimeError("No separating price for the requested probe")
            dual = np.zeros(len(rhs))
            dual[eq], dual[~eq] = lp.eqlin.marginals, -lp.ineqlin.marginals
            active = np.flatnonzero(dual)
            error = dual[active] @ A[active]
            if error.max() <= 1e-7:
                v = np.rint(dual*10**9).astype(np.int64)
                return [[int(a), int(v[a])] for a in np.flatnonzero(v)]
            for lo, hi in zip(offsets, offsets[1:]):
                ix = lo+np.argpartition(error[lo:hi], -12)[-12:]
                keep[ix[error[ix] > 1e-7]] = True
        raise RuntimeError("Column generation stalled")

    # The first probe warms the basis. Each pricing pass uses the full
    # domain. The final integer replay tests every coupled pair.
    separate(36, 36)
    cuts.append(separate(29, 36))
    separate(0, 36)
    cuts.append(separate(0, 30))
    m, b, _, q, e, _, l, r = data.T
    g = l+r-m+q-2*(b-labels[:, 0])
    first = (roles == 1) & (q == 21) & (e == 13)
    # For the positive proposals only, try equal survivor selections
    # and force the presence of a maximum-score first vertex.
    off = (roles == 0) & (labels[:, 1] == 0)
    use = (keep | first) & (~off | (q == 8) | (g > 8))
    for name, lo, hi, expected in BANDS:
        rhs = base.copy()
        rhs[:ct.size] = np.maximum(ct*lo, ct*hi).ravel()
        rows, den = reconstruct(A[:, use], rhs, eq, first[use], roles[use], data[use], labels[use])
        assert all(set(range(lo, hi+1)) <= possible(rows, den, wide).keys() for wide in (0, 1))
        assert den == expected and canonical(rows) == canonical(archived("LayerBands177", name))
        print(name, "exact assignment reproduced")
    cuts.append(separate(0, 19))
    return cuts


def small_profiles(seconds):
    """Reproduce the integral live labels with integer reweighting.

    This optional search uses a shortlist and a fixed first score.
    Neither restriction enters the full-domain screen or replay.
    """
    from scipy.optimize import Bounds, LinearConstraint, linprog, milp
    from search_live177 import candidates, reweight_pool

    def domain(g):
        nonlocal slack
        block = candidates(g)
        slack = block[0][:, g.index["paid"]].copy()
        return block

    slack = None
    A, rhs, eq, ub, roles, data, labels = build_matrix(
        False, False, False, True, False, 386, True, None, range(1, 20), True, 5,
        nine=True, stage=True, domain=domain)
    rows, ct = layer_rows(slack, roles, data, labels)
    p = len(ub)-len(roles)
    A = np.vstack([np.pad(rows, ((0, 0), (0, p))), A])
    rhs = np.r_[np.zeros(len(rows), int), rhs]
    eq = np.r_[np.zeros(len(rows), bool), eq]
    pool = reweight_pool()
    for src, names in (("Nine177", ("Nine177", "NineSix177", "NineFifths177")),
                       ("Stage177", ("Stage177", "StageWide177")),
                       ("Split177", ("Split177", "SplitWide177", "SplitFive177"))):
        pool.update((r, *d, *u) for name in names for _, r, d, u in archived(src, name))
    old = np.array([(ROLES[r], *d, *u) in pool for r, d, u in zip(roles, data, labels)] + [True]*p)
    on = np.r_[(labels[:, 1] > 0) | (roles == 2), np.zeros(p, bool)]

    def solve(i, j, den, fixed=None):
        rhs[:ct.size] = (ct*np.array([[i], [j]])*DEN).ravel()
        lp = linprog(np.zeros(len(ub)), A_ub=-A[~eq], b_ub=-rhs[~eq],
                     A_eq=A[eq], b_eq=rhs[eq], method="highs-ds")
        if not lp.success:
            raise RuntimeError(lp.message)
        use = old | (lp.x > 1e-7)
        target = rhs*den//DEN
        target[-p-1] = 1
        unit = np.ones(len(ub), int)
        cost = np.zeros(len(ub), int)
        x = np.zeros(len(ub), int)
        if fixed is None:
            unit[:len(roles)] += (den-1)*(labels[:, 1]+(roles == 2))
        else:
            assert not np.any(fixed[on] % 16)
            ref = fixed.copy()
            ref[-p:] = 1
            x[on] = ref[on]//16*den
            use = (use | (ref > 0)) & ~on
            cost = (ref == 0).astype(int)
        goal = target-A@x
        constraints = LinearConstraint(A[:, use]*unit[use], goal, np.where(eq, goal, np.inf))
        result = milp(cost[use], integrality=1, bounds=Bounds(0, ((ub*den//DEN)//unit)[use]),
                      constraints=constraints, options={"time_limit": seconds, "mip_rel_gap": 100})
        if result.x is None:
            raise RuntimeError(result.message)
        x[use] = np.rint(result.x)*unit[use]
        assert np.all(A@x >= target) and np.all((A@x)[eq] == target[eq])
        return x

    base = solve(4, 4, 16)
    for name, i, j, den in SMALL:
        x = solve(i, j, den, None if den == 64 else base)
        sample = [(int(n), ROLES[r], d.tolist(), u.tolist())
                  for n, r, d, u in zip(x, roles, data, labels) if n]
        check_stage(sample, den)
        assert i in possible(sample, den, False) and j in possible(sample, den, True)
        assert canonical(sample) == canonical(archived("Layers177", name))
        print(name, "integer proposal reproduced", flush=True)


def canonical(rows):
    return sorted((r, *d, *u, n) for n, r, d, u in rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", type=Path, help="optional SciPy and SymPy search, new output path")
    parser.add_argument("--small", action="store_true", help="repeat the three small integer searches")
    parser.add_argument("--seconds", type=int, default=90, help="per small integer solve")
    args = parser.parse_args()
    if args.small:
        small_profiles(args.seconds)
        if not args.regenerate:
            raise SystemExit(0)
    matrix = exact_matrix()
    prices = propose(matrix) if args.regenerate else json.loads(CUTS.read_text())
    replay(matrix, prices)
    if args.regenerate:
        with args.regenerate.open("x") as out:
            out.write("[\n"+",\n".join("  "+json.dumps(c, separators=(",", ":")) for c in prices)+"\n]\n")
