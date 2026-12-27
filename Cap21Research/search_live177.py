"""Optional search at the single order-177 obstruction cell.

Reuse the original shortlist and add loss and live labels before choosing
multiplicities. No new direction search is needed.
"""
import argparse
import json
from pathlib import Path

import numpy as np

from live177 import CELL, DEN, HEIGHT, verify
from paired_search import ROLES, SIGNED, integer_solution
from search177 import PairedDomain, shortlist

SCORE = 6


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


def search(seconds):
    g = PairedDomain(21, 177)
    s, k, peak = CELL
    ci = g.cells.index((s, k))
    mat, data, roles, loss, live, link, extra = candidates(g)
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
    mat[:, g.index["paid"]] -= 2*np.maximum(0, 7-w)*(roles == 0)
    mat[:, g.index["bare"]] -= loss
    contacts = (8+e)*(roles == 2)-link
    energy = extra+e*(roles == 2)
    upper = np.c_[np.eye(4, dtype=int)[roles], mat[:, use], side, live, contacts, energy, first].T
    p = len(parity)
    A = np.block([[upper, np.zeros((len(upper), p), dtype=int)],
                  [parity, -2*np.eye(p, dtype=int)]])
    rhs = np.r_[DEN*g.counts[ci, :4], DEN*g.rhs[ci, use], 0, 0, DEN*(g.q-1),
                0, DEN*g.beta, 1, np.zeros(p, int)]
    equal = np.r_[np.ones(4, bool), [x in (SIGNED | {"bare"}) for x in np.array(g.names)[use]],
                  False, False, False, True, False, False, np.ones(p, bool)]
    ub = np.r_[rhs[roles], np.full(p, DEN*g.order*g.cap)]
    x = integer_solution(A, rhs, equal, ub, "highs", seconds)
    labels = np.c_[loss, live, link, extra]
    result = [(int(y), ROLES[r], d.tolist(), u.tolist())
              for y, r, d, u in zip(x, roles, data, labels) if y]
    print(verify(result))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seconds", type=int, default=180)
    args = parser.parse_args()
    result = search(args.seconds)
    with args.output.open("x") as out:
        json.dump(result, out)
