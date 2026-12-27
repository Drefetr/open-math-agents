"""Optional shortlist search for degree-nine, live link and layer count profiles.

Linear programming supplies extra candidate rows for the denominator-six
runs. The denominator-five run uses the union of earlier proposal supports.
For the live link tests a second integer solve reweights the denominator-32
proposal to denominator 12, preserving every live multiplicity.
The split runs require both branch inequalities on one assignment.
Only the independent integer replay and Lean certificates establish feasibility.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from live177 import DEN, archived, check_nine, check_stage, check_split
from paired_search import ROLES
from search_live177 import build_matrix, reweight_pool

# Additional support from two denominator-six and two exploratory denominator-32
# solutions. Each tuple contains the role, eight host/pair fields and four labels.
# No multiplicities from those solutions enter the integer program.
EXTRA = {
    ('idle', 2, 19, 8, 2, 0, 0, 18, 18, 0, 0, 0, 0),
    ('pre', 8, 13, 3, 8, 0, 11, 0, 0, 0, 0, 0, 0),
    ('pre', 9, 12, 4, 9, 1, 12, 0, 0, 0, 0, 0, 0),
    ('pre', 14, 7, 2, 14, 1, 6, 0, 0, 0, 0, 0, 0),
    ('stay', 9, 12, 1, 9, 0, 0, 16, 15, 0, 0, 0, 0),
    ('stay', 20, 1, 1, 18, 0, 0, 8, 7, 0, 1, 0, 1),
    ('stay', 20, 1, 1, 18, 0, 0, 8, 7, 0, 1, 1, 0),
    ('stay', 20, 1, 1, 18, 0, 0, 8, 7, 0, 1, 1, 1),
    ('stay', 20, 1, 1, 18, 0, 0, 8, 8, 0, 1, 1, 1),
    ('stay', 21, 0, 0, 18, 0, 0, 7, 7, 0, 1, 1, 2),
    ('stay', 21, 0, 0, 18, 0, 0, 8, 7, 0, 1, 0, 2),
}


SCALES = {"Nine177": 6, "NineSix177": 6, "NineFifths177": 5, "StageWide177": 32, "Stage177": 12,
          "SplitWide177": 32, "Split177": 20, "SplitFive177": 24}


def search(profile, seconds):
    split = profile.startswith("Split")
    stage = split or profile in ("StageWide177", "Stage177")
    fixed = profile not in ("Nine177", "SplitFive177")
    # For the fixed histogram, propose M = 11 alone. Test every
    # threshold on the returned rows. The free search uses more rows.
    thresholds = (11,) if split else ()
    if profile == "SplitFive177":
        thresholds += tuple(t for t in reversed(range(22)) if t != 11)
    den = SCALES[profile]
    A, rhs, equal, ub, roles, data, labels = build_matrix(
        intrinsic=False, clients=False, seed=False, link_cut=True, fixed=fixed, incidence=386,
        excess=True, pattern="six" if fixed else None, thresholds=range(1, 20),
        exits=True, crossings=5, nine=True, stage=stage, layer_thresholds=thresholds)
    p = len(ub)-len(roles)
    keys = [(ROLES[r], *d, *u) for r, d, u in zip(roles, data, labels)]
    pool = reweight_pool()
    x = np.zeros(len(ub), int)
    if stage:
        pool.update((r, *d, *u) for name in ("Nine177", "NineSix177", "NineFifths177")
                    for _, r, d, u in archived("Nine177", name))
    if split:
        pool.update((r, *d, *u) for name in ("Stage177", "StageWide177")
                    for _, r, d, u in archived("Stage177", name))
    old = np.array([row in pool for row in keys] + [True]*p)
    if profile == "Stage177":
        use = np.zeros(len(ub), bool)
    elif den == 5:
        use = old | np.array([row in EXTRA for row in keys] + [True]*p)
    else:
        # Use the original scaled problem for selecting a sparse support.
        lp = linprog(np.zeros(len(ub)), A_ub=-A[~equal], b_ub=-rhs[~equal],
                     A_eq=A[equal], b_eq=rhs[equal], bounds=list(zip(np.zeros(len(ub)), ub)),
                     method="highs-ds")
        if not lp.success:
            raise RuntimeError(lp.message)
        use = old | (lp.x > 1e-6)

    if profile in ("Stage177", "Split177"):
        # Keep the integer live counts of the higher-denominator search.
        source = "SplitWide177" if split else "StageWide177"
        wide = search(source, seconds)
        d = SCALES[source]
        ref = {(r, *data_row, *u): n for n, r, data_row, u in wide}
        counts = np.array([ref.get(key, 0) for key in keys] + [1]*p)
        on = np.r_[labels[:, 1] == 1, np.zeros(p, bool)]
        assert counts[:-p].sum() == 177*d and not np.any(counts[on] % d)
        x[on] = counts[on]//d*den
        use = ((counts > 0) | use) & ~on

    # First-step presence is the sole lower bound independent of the scale.
    assert rhs[-p-1] == 1
    rhs[-p-1] = 0
    assert not np.any(rhs % DEN) and not np.any(ub % DEN)
    rhs, ub = rhs//DEN*den, ub//DEN*den
    rhs[-p-1] = 1
    unit = np.ones(len(ub), int)
    if fixed and profile not in ("Stage177", "Split177"):
        unit[:len(roles)] += (den-1)*labels[:, 1]
    use &= ub > 0
    if profile == "Split177":
        objective = (counts == 0).astype(int)
    elif (stage and fixed) or profile == "NineSix177":
        objective = np.zeros(len(ub), int)
    else:
        objective = (~old).astype(int)
    target = rhs-A@x
    M = A[:, use]*unit[use]
    result = milp(objective[use], integrality=1, bounds=Bounds(0, (ub//unit)[use]),
                  constraints=LinearConstraint(M, target, np.where(equal, target, np.inf)),
                  options={"time_limit": seconds, "mip_rel_gap": 100})
    if result.x is None:
        raise RuntimeError(result.message)
    x[use] = np.rint(result.x).astype(int)*unit[use]
    assert np.all(x >= 0) and np.all(x <= ub)
    assert np.all(A@x >= rhs) and np.all((A@x)[equal] == rhs[equal])
    rows = [(int(y), ROLES[r], d.tolist(), u.tolist())
            for y, r, d, u in zip(x, roles, data, labels) if y]
    replay = check_split if split else check_stage if stage else check_nine
    print(profile, den, replay(rows, den))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=tuple(SCALES))
    parser.add_argument("output", type=Path)
    parser.add_argument("--seconds", type=int, default=180)
    args = parser.parse_args()
    proposal = search(args.profile, args.seconds)
    with args.output.open("x") as out:
        json.dump(proposal, out)
