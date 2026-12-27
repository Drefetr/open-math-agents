"""Replay the archived directions at 177 and check the residual-cell obstruction."""
import json
import numpy as np

from paired_domain import PairedDomain
from check_profiles import ROOT, Z, attach, edge_totals, joint_check, read, tag_list

CELL = (94, 35, -20)


def replay(grid):
    assert (grid.cap, grid.order, grid.q, grid.beta) == (21, 177, 20, 16)
    prices = json.loads((ROOT / "prices178.json").read_text())
    assert len(prices) == 64 and sum(len(p["lines"]) for p in prices) == 219
    best = None
    for price in prices:
        _, margins = grid.certificate(price)
        best = margins if best is None else np.maximum(best, margins)
    assert best.shape == (37, 12561)
    covered = int((best > 0).sum())
    assert (covered, best.size-covered) == (442941, 21816)
    assert min((Z(21, 177, d), d) for d in range(22)) == (125, 21)
    s, k, m = CELL
    assert best[grid.peaks.index(m), grid.cells.index((s, k))] == -5894891
    print(f"177 replay, {best.size*len(prices)} comparisons, {covered} of {best.size} covered, "
          f"{best.size-covered} residual, comparison margin 125.")
    return best


def check(rows, den):
    degrees, scores = joint_check(21, 177, rows, den)
    (cross, _, _, required, available), paid, exterior = edge_totals(rows)
    slack = 2*(available-required)
    assert slack == paid-2*exterior >= 0
    outside = full = rounded = 0
    for count, role, (m, b, a, q, _, _, left, right) in rows:
        if role == "stay":
            short = max(0, 7+m-q+2*b-left-right)
            outside += count*max(0, short-2*a)
            full += count*short
            rounded += count*((short+1)//2)
    assert 2*outside <= slack and 2*full <= slack+4*cross and 2*rounded <= slack+2*cross
    return degrees, scores, (slack, cross, outside, full, rounded), (required, available)


def witness():
    source = ROOT / "lean/Seven177.lean"
    hosts = list(read(source, "Seven177Hosts"))
    tags = tag_list(source, "Seven177Tags")
    rows = attach(hosts, tags)
    result = check(rows, 4)
    assert result == ([8504, 8486], [48, 0], (0, 7, 0, 9, 7), (1332, 1332))
    print(f"177 witness at {CELL}, denominator 4, {len(hosts)} hosts, {len(tags)} tags, "
          f"degrees {result[0]}, comparisons {result[1]}, seven totals {tuple(map(int, result[2]))}, "
          f"marked payment {tuple(map(int, result[3]))}.")


def controls():
    # A single constant line recovers the detached degree bound. The fee
    # only lowers the two deletion maxima. Vary q and beta independently.
    for c, n, q, beta in [(20, 162, 20, 16), (22, 56, 21, 17)]:
        grid = PairedDomain(c, n, q=q, beta=beta)
        p = dict(paid=17, Z=2, F=3, G=2, H=7, reserve=4, energy=6, bare=5,
                 inactive=-5, u=23, v=-4, **{f"cs{grid.width}": 12})
        table, score = grid.certificate(dict(p=p, pen=0, lines=[[0, 0]]))
        assert np.all(score >= grid.margins(p))
        assert len(table["shift"]) == n-q+1
        assert grid.cells[-1] == (n, n-q)
        assert (grid.peaks.start, grid.peaks[-1]) == (3-2*(c-8), c-8)
        assert score.shape == (3*(c-8)-2, (n-q+1)*(n-q+2)//2)
        # Check the seven-neighbour correction with both signs of slope.
        grid.certificate(dict(p=p, pen=2, lines=[[-2, 7], [3, -5]]))
    print("Parameterized paired replay controls passed for caps 20 and 22.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    replay(PairedDomain(21, 177))
    witness()
    controls()
