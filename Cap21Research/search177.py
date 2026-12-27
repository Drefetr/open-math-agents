"""Optional residual-cell search. Only the resulting profile enters Lean."""
import argparse
import json
from pathlib import Path

import numpy as np

from paired177 import CELL, PairedDomain, check, replay
from paired_search import ROLES, SIGNED, integer_solution, types

# A rounded continuous price at CELL, used only to shortlist rows within
# one unit of their group maximum. These numbers have no proof obligation.
UNIT = 1_000_000
PENALTY = 456581
SEED = {
    "u": 1774313, "v": 42548, "inactive": -408779, "Z": 5326, "paid": UNIT,
    "F": 33463, "G": 27819, "H": 17394, "reserve": 2450160, "bare": 2*PENALTY,
    "c-19": 312773, "c-18": 140826, "c-17": 171959, "c-16": 76489,
    "c-15": 377109, "c-14": 138722, "c-13": 194606, "c-12": 114411,
    "c-11": 197459, "c-10": 63328, "c-9": 208382, "c-8": 12696,
    "c-7": 238447, "c-5": 261053, "c-3": 101918, "t-3": 121765,
    "c-2": 13021, "t-1": 153908, "ts-1": 39260, "cs1": 25260, "t1": 62099,
    "ts1": 93548, "ts2": 152626, "ts3": 136738, "ts4": 123046, "ts5": 110487,
    "ts6": 101425, "cs7": 2464, "ts7": 91820,
}


def shortlist(g):
    s, k, m = CELL
    prices = g.prices(SEED)
    live = [tuple(x[1:]) for x in types(g.cap) if x[0]]
    idle = np.array([x[1:] for x in types(g.cap) if not x[0]])
    choices = np.array([x+(e, B) for x in live for e in range(x[3]-7)
                        for B in range(x[1]-x[2], x[1]+1)])
    active = g.A.copy()
    active[:, g.index["paid"]] -= 2*g.marked
    active[:g.first, g.index["reserve"]] = 2*g.exterior <= m+2*g.width
    off = g.I.copy()
    off[:, g.index["G"]], off[:, g.index["H"]] = g.G[s], g.H[s]

    def terminal(coeff):
        rows = np.outer(g.degrees, coeff)
        rows[:, g.index["Z"]] = g.deficiency[k]
        return rows

    matrices, labels, groups = [], [], []

    def add(rows, data):
        matrices.append(rows)
        labels.append(data)
        groups.append(np.full(len(rows), len(groups), dtype=int))

    # Maximise over the full width for ranking. Only propose pairs with
    # nearly equal degrees for the integer search.
    tag = terminal(g.tag)
    left, right = np.indices((g.cap+1, g.cap+1)).reshape(2, -1)
    total = left+right
    z, b, a, q = np.array(live).T
    values = ((active[:g.first] @ prices)[:, None] + (tag[left]+tag[right]) @ prices
              - PENALTY*np.maximum(0, g.seven[:, None]-total))
    valid = total <= (z+2*b)[:, None]
    take = valid & (values >= values[valid].max()-UNIT) & (abs(left-right) <= 1)
    i, j = np.nonzero(take & (total >= (z-q+2*(b-a))[:, None]))
    add(active[i]+tag[left[j]]+tag[right[j]],
        np.c_[np.array(live)[i], np.zeros((len(i), 2), int), left[j], right[j]])
    for start in (g.first, g.final):
        score = g.score[start:start+len(choices)]
        rows = active[start:start+len(choices)]
        valid = score >= m if start == g.first else score <= m
        values = rows @ prices
        i = np.flatnonzero(valid & (values >= values[valid].max()-UNIT))
        add(rows[i], np.c_[choices[i], np.zeros((len(i), 2), int)])
    untagged = terminal(g.idle)
    z, b, a, q = idle.T
    values = (off @ prices)[:, None] + 2*(untagged @ prices)
    valid = (2*g.degrees <= (z+2*b)[:, None]) & (2*g.degrees >= (z-q+2*(b-a))[:, None])
    i, j = np.nonzero(valid & (values >= values.max()-UNIT))
    add(off[i]+2*untagged[j], np.c_[idle[i], np.zeros((len(i), 2), int), j, j])
    return np.vstack(matrices), np.vstack(labels), np.concatenate(groups)


def search(seconds):
    g = PairedDomain(21, 177)
    s, k, m = CELL
    ci = g.cells.index((s, k))
    if replay(g)[g.peaks.index(m), ci] > 0:
        raise ValueError("Search only a residual cell")
    mat, data, roles = shortlist(g)
    use = (g.cut == -99) | (g.cut > m)
    z, b, a, q, e, B, left, right = data.T
    parity = np.array([a*(roles < 3), q*(roles < 3), (b-a)*(roles == 3),
                       (z-q)*(roles == 3), left, right])
    initial = 3*(q-8)+2*b-2*g.width
    take = np.flatnonzero((roles == 3) | (initial <= 6))
    first = ((roles == 1) & (initial == 6) & (e == q-8) & (B == b)).astype(int)
    side = g.deficiency[k, data[:, 6:]] * ((roles == 0) | (roles == 3))[:, None]
    slack = mat[:, g.index["paid"]]
    cross = mat[:, g.index["bare"]]
    full = np.maximum(0, 7+z-q+2*b-left-right)*(roles == 0)
    outside = np.maximum(0, full-2*a)
    seven = np.c_[slack-2*outside, slack+4*cross-2*full, slack+2*cross-2*((full+1)//2)]
    upper = np.c_[np.eye(4, dtype=int)[roles], mat[:, use], side, seven, first][take].T
    p = len(parity)
    A = np.block([[upper, np.zeros((len(upper), p), dtype=int)],
                  [parity[:, take], -2*np.eye(p, dtype=int)]])
    rhs = np.r_[4*g.counts[ci, :4], 4*g.rhs[ci, use], 0, 0, 0, 0, 0, 1, np.zeros(p, int)]
    equal = np.r_[np.ones(4, bool), [x in SIGNED for x in np.array(g.names)[use]],
                  np.zeros(6, bool), np.ones(p, bool)]
    ub = np.r_[rhs[roles[take]], np.full(p, 4*g.order*g.cap)]
    print("Candidate counts", np.bincount(roles[take]), flush=True)
    x = integer_solution(A, rhs, equal, ub, "highs", seconds)
    rows = [(int(y), ROLES[roles[i]], data[i].tolist()) for i, y in zip(take, x) if y]
    print(check(rows, 4))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seconds", type=int, default=120)
    args = parser.parse_args()
    result = search(args.seconds)
    with args.output.open("x") as out:
        json.dump(result, out)
