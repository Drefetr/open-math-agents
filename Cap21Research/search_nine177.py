"""Optional shortlist search for the three degree-nine obstruction profiles.

Linear programming supplies extra candidate rows for the denominator-six
runs. The denominator-five run uses the union of earlier proposal supports.
Only the independent integer replay and Lean certificates establish feasibility.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from live177 import DEN, check_nine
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


def search(profile, seconds):
    fixed = profile != "Nine177"
    den = 5 if profile == "NineFifths177" else 6
    A, rhs, equal, ub, roles, data, labels = build_matrix(
        intrinsic=False, clients=False, seed=False, link_cut=True, fixed=fixed, incidence=386,
        excess=True, pattern="six" if fixed else None, thresholds=range(1, 20),
        exits=True, crossings=5, nine=True)
    p = len(ub)-len(roles)
    keys = [(ROLES[r], *d, *u) for r, d, u in zip(roles, data, labels)]
    pool = reweight_pool()
    old = np.array([row in pool for row in keys] + [True]*p)
    if den == 5:
        use = old | np.array([row in EXTRA for row in keys] + [True]*p)
    else:
        # Use the original scaled problem for selecting a sparse support.
        lp = linprog(np.zeros(len(ub)), A_ub=-A[~equal], b_ub=-rhs[~equal],
                     A_eq=A[equal], b_eq=rhs[equal], bounds=list(zip(np.zeros(len(ub)), ub)),
                     method="highs-ds")
        if not lp.success:
            raise RuntimeError(lp.message)
        use = old | (lp.x > 1e-6)

    # First-step presence is the sole lower bound independent of the scale.
    assert rhs[-p-1] == 1
    rhs[-p-1] = 0
    assert not np.any(rhs % DEN) and not np.any(ub % DEN)
    rhs, ub = rhs//DEN*den, ub//DEN*den
    rhs[-p-1] = 1
    unit = np.ones(len(ub), int)
    if fixed:
        unit[:len(roles)] += (den-1)*labels[:, 1]
    use &= ub > 0
    objective = np.zeros(len(ub), int) if profile == "NineSix177" else (~old).astype(int)
    M = A[:, use]*unit[use]
    result = milp(objective[use], integrality=1, bounds=Bounds(0, (ub//unit)[use]),
                  constraints=LinearConstraint(M, rhs, np.where(equal, rhs, np.inf)),
                  options={"time_limit": seconds, "mip_rel_gap": 100})
    if result.x is None:
        raise RuntimeError(result.message)
    x = np.zeros(len(ub), int)
    x[use] = np.rint(result.x).astype(int)*unit[use]
    assert np.all(x >= 0) and np.all(x <= ub)
    assert np.all(A@x >= rhs) and np.all((A@x)[equal] == rhs[equal])
    rows = [(int(y), ROLES[r], d.tolist(), u.tolist())
            for y, r, d, u in zip(x, roles, data, labels) if y]
    print(profile, den, check_nine(rows, den))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=("Nine177", "NineSix177", "NineFifths177"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--seconds", type=int, default=180)
    args = parser.parse_args()
    proposal = search(args.profile, args.seconds)
    with args.output.open("x") as out:
        json.dump(proposal, out)
