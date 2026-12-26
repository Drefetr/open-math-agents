"""Optional search for exact obstructions, with Lean source as output."""
import argparse
from pathlib import Path

import numpy as np
from scipy.optimize import LinearConstraint, milp

from replay import Domain
from Cap20Research.replay import SIGNED, types
from Cap20Research.search import solve

S, K, M = 94, 35, -20
ROLES = ["stay", "pre", "last", "idle", "d0", "d1"]


def sample(role, row):
    """Translate a graph row, labelled deletion or terminal degree to Lean."""
    if role in ("d0", "d1"):
        return f"⟨{role},⟨0,0,0,0,false⟩,0,0,{row}⟩"
    live, z, b, a, w = row[:5]
    e, B = row[5:] or [0, 0]
    flag = "true" if live else "false"
    return f"⟨{role},⟨{z},{b},{a},{w},{flag}⟩,{e},{B},0⟩"


def profile(order, denominator):
    dom = Domain(21, order)
    ci = dom.cells.index((S, K))
    price, _ = solve(dom, dom.peaks.index(M), ci, [])
    active = [list(x) for x in types(dom.cap) if x[0]]
    idle = [list(x) for x in types(dom.cap) if not x[0]]
    choices = [x + [e, B] for x in active for e in range(x[4]-7)
               for B in range(x[2]-x[3], x[2]+1)]
    degrees = list(range(dom.cap+1))
    groups = [active, choices, choices, idle, degrees, degrees]
    group = np.repeat(np.arange(6), list(map(len, groups)))
    items = [x for rows in groups for x in rows]

    def terminal(coef):
        rows = np.outer(dom.degrees, coef)
        rows[:, dom.index["Z"]] = dom.deficiency[K]
        return rows

    off = dom.I.copy()
    off[:, dom.index["G"]] = dom.G[S]
    off[:, dom.index["H"]] = dom.H[S]
    rows = np.vstack((dom.A, off, terminal(dom.idle), terminal(dom.tag)))
    rows[:dom.first, dom.index["reserve"]] = 2*dom.exterior <= M+2*dom.width
    eligible = np.r_[np.ones(dom.first, dtype=bool), dom.score[dom.first:dom.final] >= M,
                     dom.score[dom.final:] <= M, np.ones(len(rows)-len(dom.A), dtype=bool)]
    keep = (dom.cut == -99) | (dom.cut > M)
    # Restrict the search to rows close to a price maximum in their group.
    value = rows[:, keep] @ dom.prices(price)[keep]
    maxima = np.array([value[eligible & (group == i)].max() for i in range(6)])
    use = np.flatnonzero(eligible & (maxima[group]-value <= 1000))
    matrix = np.c_[np.eye(6, dtype=int)[group[use]], rows[use][:, keep]].T
    target = np.r_[dom.counts[ci], dom.rhs[ci, keep]] * denominator
    equal = np.r_[np.ones(6, dtype=bool), np.array([x in SIGNED for x in dom.names])[keep]]
    bounds = LinearConstraint(matrix, target, np.where(equal, target, np.inf))
    result = milp(np.ones(len(use)), integrality=1, constraints=bounds)
    if result.x is None:
        raise ArithmeticError(result.message)
    weights = np.rint(result.x).astype(int)
    # Recheck the proposed counts with unbounded integers before emission.
    sums = matrix.astype(object) @ weights.astype(object)
    if (weights < 0).any() or (sums < target).any() or (sums[equal] != target[equal]).any():
        raise ArithmeticError("inexact profile")
    entries = [f"  ({w},{sample(ROLES[group[i]], items[i])})" for i, w in zip(use, weights) if w]
    return f"def profile{order} : Profile := [\n" + ",\n".join(entries) + f"""]

theorem impossible{order} (b : Bid) :
    Scalar.accepts (atOrder {order}) b {S} {K} ({M}) = false :=
  obstruction (L:=profile{order}) (D:={denominator}) (by decide +kernel) b

#print axioms impossible{order}

"""


def generate():
    header = """import Dual21

/-! Exact weighted profiles. In each pair, the first entry counts copies
    in units of 1/D. The second entry is the tagged sample. -/
namespace Erdos151.Cap21.Limit
open Role

set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""
    proofs = "".join(profile(n, 65536 if n == 178 else 1024) for n in range(173, 179))
    return header + proofs + "end Erdos151.Cap21.Limit\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    with parser.parse_args().destination.open("x") as output:
        output.write(generate())
