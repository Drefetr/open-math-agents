"""Integer replay of the marked-contact certificate at (94, 35, -20).

Read the bid and rates from Lean. Enumerate the unrestricted host domain
and reconstruct the three comparison tables independently of the prover.
"""
import csv
from pathlib import Path
import re

import numpy as np

from paired_domain import PairedDomain, types
from search_exact177 import full_domain
from search_sorted177 import endpoints

HERE = Path(__file__).resolve().parent
PLAN = (HERE/"lean"/"FrontierPlan.lean").read_text()


def numbers(s):
    return tuple(map(int, re.findall(r"-?\d+", s)))


def prices():
    rates = [numbers(x) for x in re.findall(r"⟨([^⟩]+)⟩", PLAN.split("def rates")[1].splitlines()[0])]
    assert len(rates) == 21 and all(6 <= h <= 39 and 0 < w < 10**6 for h, w in rates)
    head, cuts = PLAN.split("def offer : Offer :=")[1].split("def limits")[0].split("[")
    names = "u v inactive Z paid F G H root energy reserve".split()
    bid = dict(zip(names, numbers(head), strict=True))
    for item in re.findall(r"⟨([^⟩]+)⟩", cuts):
        r, c, t, cs, ts = numbers(item)
        assert -20 < r <= 13 and f"c{r}" not in bid
        bid.update({f"c{r}": c, f"t{r}": t, f"cs{r}": cs, f"ts{r}": ts})
    cross, penalty, zero = numbers(cuts.split("]")[1])
    assert (cross, penalty, zero) == (15194633, 0, 0) and bid["reserve"] == 0
    return bid, cross, rates


def packed(name, values):
    word = int(re.search(rf"def {name} := (0x[0-9a-f]+)", PLAN)[1], 16)
    for val in values:
        assert (word & (2**46-1))-2**45 == int(val)
        word >>= 46
    assert word == 0


def pair_table(line):
    return np.array([max(line[i]+line[t-i] for i in range(max(0, t-21), min(t, 21)+1))
                     for t in range(43)])


def replay():
    if not __debug__:
        raise RuntimeError("Run without -O")
    grid = PairedDomain(21, 177)
    bid, cross, rates = prices()
    residual = bid["paid"]-sum(w for _, w in rates)
    assert residual == 6412125
    # Domain.prices checks all trajectory prices. The crossing equation
    # is evaluated separately. The count and excess prices are nonnegative.
    p = grid.prices(bid)
    count, energy = 23275647, 5275264
    assert f"def bonus : ℤ := {count}*19 + {energy}*60" in PLAN
    target = int(grid.rhs[grid.cells.index((94, 35))] @ p)+count*19+energy*60
    line = grid.deficiency[35]*bid["Z"]-bid["paid"]*np.arange(22)
    best = pair_table(line)
    inactive = np.maximum.accumulate(pair_table(line-bid["inactive"]*np.arange(22)))
    packed("lines", best)
    packed("idle", inactive)
    # Include even inactive hosts with no legal repeated degree. Any two
    # terminal degrees up to the width ceiling are allowed in this bound.
    off = np.array([x for x in types(21) if not x[0]])
    assert len(off) == 12188
    idle_max = max(grid.I @ p + grid.G[94]*bid["G"] + grid.H[94]*bid["H"] +
                   inactive[off[:, 1]+2*off[:, 2]])

    mat, data, role, loss, v, j, h = full_domain(grid)
    assert np.bincount(role).tolist() == [135744, 23387, 5253, 82995]
    m, b, _, q, e, B, left, right = data.T
    stay, pre, last, idle = (role == r for r in range(4))
    g = left+right-m+q-2*(b-loss)
    height = 3*e+2*B
    assert (height[last] <= 6).all() and (height[pre] >= 6).all()
    # All arrays below are int64. Bound the dot product and allow a
    # further 10^12 per row for prices on labels and marked contacts.
    assert mat.dtype == data.dtype == np.int64
    assert np.abs(data).max() <= 21 and np.abs(mat).max() <= 10**6
    assert sum(map(abs, p.tolist()))*10**6+10**12 < 2**63
    gain = count*v + energy*(2*v+h-j) - 2*residual*stay*np.maximum(0, 7-g)
    gain += last*energy*(8+2*e)
    for H, w in rates:
        early = pre & (height > H)
        late = (pre | last) & ~early
        pending = late*np.maximum(0, q-8-(H-2*B)//3)
        live = v*np.maximum(0, q-g-j+h-(H-2*(b-loss))//3)
        gain += 2*w*(early*(16+2*e-q)-pending-live)
    score = mat @ p + gain + cross*(mat[:, grid.index["bare"]]-loss)
    assert score[idle].max() <= idle_max
    top = [int(score[role == r].max()) for r in range(3)]+[int(idle_max)]
    assert (*top, 0, 0) == numbers(PLAN.split("def limits")[1].split("⟨")[1].split("⟩")[0])
    # Remove the host and crossing charge, then maximise over live labels
    # and all total degrees at fixed (q, exterior marked, surviving bare).
    values = np.full((22, 22, 22), -2**62, dtype=np.int64)
    np.maximum.at(values, (q[stay], (m-q)[stay], (b-loss)[stay]),
                  (best[left+right]+gain)[stay])
    packed("costs", (values[x, r, y] for x in range(8, 22)
                     for r in range(22-x) for y in range(22-x-r)))
    upper = sum(n*val for n, val in zip((58, 35, 1, 83), top))
    assert (upper, target, target-upper) == (4205779123, 4211405765, 5626642)
    pairs = {(f, ij, x) for _, (*_, ((f, ij, _, _, t, *_), *_)) in endpoints()
             for x in range(t+1)}
    with (HERE/"sorted177.csv").open() as stream:
        rows = csv.DictReader(stream)
        table = {(r["H_positive"]+r["Z_positive"], (int(r["light_layers"]), int(r["broad_layers"])),
                  int(r["X"])) for r in rows if r["attained"] == "1"}
    assert pairs == table and len(pairs) == 444
    print(f"Frontier177, {len(role)} columns, {len(off)} inactive hosts, {len(rates)} thresholds")
    print(f"Upper {upper} < target {target}, gap {target-upper}, all {len(pairs)} branch/X pairs excluded")


if __name__ == "__main__":
    replay()
