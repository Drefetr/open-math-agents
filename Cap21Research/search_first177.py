"""Enforce one whole first deletion at (94,35,-20).

Default replay reads the thirteen Lean profiles and nine sparse integer
prices. No solver is used. Check every score on the full sharp domain,
including tied types, then reproduce the finite Lean projection table.
"""
import argparse
from collections import Counter
import json
from math import lcm
from pathlib import Path

import numpy as np

from live177 import archived
from paired_search import ROLES
from search_exact177 import canonical, layer_grid, reconstruct
from search_fork177 import ARCHIVE, FLAGS, extend, margins, matrix, seed, support, validate, weights, witness
from search_shared177 import passed

CUTS = Path(__file__).with_name("first_cuts177.json")
TABLE = CUTS.parent / "lean/FirstBounds177.lean"
OLD = json.loads(ARCHIVE.read_text())["outside"]
ROOTS = {"0": (18, 3, 0, 18), "1": (21, 0, 0, 21)}
DIAGONAL = [(1, 1), (10, 10)]
VERTICES = {"00": DIAGONAL, "01": DIAGONAL,
            "10": DIAGONAL+[(4, 10), (2, 9), (1, 8)],
            "11": DIAGONAL+[(4, 10), (1, 9)]}
SCORES = range(-20, 14)


def mass(rows):
    """Only identical hosts with BOTH initial labels can pool their mass."""
    top = max(3*(d[3]-8)+2*d[1]-26 for _, r, d, _ in rows if r != "idle")
    total = Counter()
    for n, role, d, _ in rows:
        m, b, a, q, e, B = d[:6]
        if role == "pre" and e == q-8 and B == b and 3*e+2*B-26 == top:
            total[m, b, a, q] += n
    return total


def diagnostics():
    for name, den in (("Fringe177", 16), ("BareFork177", 64)):
        rows = archived("ForkSmall177", name)
        assert mass(rows) == {(14, 7, 2, 14): 1}
        assert sum(n for n, r, _, _ in rows if r == "last") == den
        print(name, "first mass", f"1/{den}", "rejected")
    for code in FLAGS:
        for i, j, den in OLD[code]["vertices"]:
            ready = mass(witness(code, i, j))
            assert (max(ready.values(), default=0) >= den) == (i == j == 1)
    print("First integrality retains 4 of 16 previous vertices.")
    fringe = {(2, 2), (2, 3), (3, 3), (3, 4), (4, 4)}
    for name, den, h, expected in (("FirstBare177", 16, 0, {(2, 2), (3, 3)}),
                                   ("FirstFringe177", 8, 11, fringe),
                                   ("FirstLive177", 64, 65, fringe)):
        rows = archived("FirstSmall177", name)
        assert mass(rows) == {ROOTS["0"]: den}
        assert [n for n, role, _, _ in rows if role == "last"] == [den]
        assert support(rows) == (h, 0, 0)
        if name == "FirstLive177":
            assert all(n % den == 0 for n, _, _, u in rows if u[1])
            assert sum(n*u[1] for n, _, _, u in rows) == 19*den
            assert sum(n*u[3] for n, _, _, u in rows) == 22*den
        actual = {p for p in passed(rows, den, layer_grid())
                  if all(min(t) >= 0 for t in margins(rows, den, p))}
        assert actual == expected
        print(name, "denominator", den, "one full first, remaining pairs", sorted(actual))


def domain(pack):
    _, _, _, _, roles, data, _ = pack
    _, b, _, q, e, B, _, _ = data.T
    score = 3*(q-8)+2*b-26
    first = (roles == 1) & (e == q-8) & (B == b)
    assert len(set(map(tuple, data[first, :4]))) == first.sum() == 2267
    assert set(score[first]) == set(SCORES) and score[roles != 3].max() == 13
    assert (e[first & (score > 11)] >= 12).all()
    return score, first


def envelope(box, score, first, cut):
    """Maximise each of the five groups. The 35 pre rows become 1 + 34.
    No restrictions on H or Z are used in the prices. Only the first
    score ceiling at Z = 0 is needed, even for the diagonal forks.
    """
    A, T, eq, n, roles, _, _ = box
    assert A.dtype == T.dtype == np.int64
    assert (T[:, n+1:n+5] == [58, 35, 1, 83]).all() and eq[n+1:n+5].all()
    assert all(type(i) is type(v) is int and 0 <= i < len(A)-3 and (eq[i] or v >= 0)
               for i, v in cut)
    assert [i for i, _ in cut] == sorted(set(i for i, _ in cut))
    idx, pr = np.array(cut, dtype=np.int64).T
    block, targets = A[idx], T[:, idx]
    bound = max(abs(int(v)) for v in (block.min(), block.max(), targets.min(), targets.max()))
    assert bound*sum(abs(v) for _, v in cut) < 2**63
    val = pr @ block
    rhs = list(map(int, targets @ pr))
    base, broad, light = rhs[:3]
    light, broad = light-broad, broad-base
    assert all(t == base+light*i+broad*j for t, (i, j) in zip(rhs, layer_grid()))
    idle = int(val[roles == 3].max())
    bounds = []
    for z in SCORES:
        selected = int(val[first & (score == z)].max())
        stay, pre, last = (int(val[(roles == r) & (score <= z)].max()) for r in range(3))
        assert selected <= pre
        bounds.append((base, light, broad, stay, pre, last, idle, selected))
    return bounds


def gap(row, p):
    base, light, broad, stay, pre, last, idle, first = row
    return base+light*p[0]+broad*p[1]-(58*stay+34*pre+last+83*idle+first)


def table_text(bands):
    lines = ['import FirstProjection',
             '', '/-! The nine price bounds at each initial score, in increasing score order.',
             '    Regenerate from the full host domain with search_first177.py. -/',
             'namespace Erdos151.Cap21.Paired.FirstScreen', '',
             'def table : List (ℤ × List Bound) := [']
    for z, band in zip(SCORES, bands):
        lines.append(f'  ({z},[')
        for i, row in enumerate(band):
            lines.append('    ⟨'+','.join(map(str, row))+'⟩'+
                         (',' if i+1 < len(band) else '])'+(',' if z < 13 else ']')))
    shape = """theorem table_shape :
    table.length = 34 ∧ (table.all fun b => decide (b.2.length = 9)) = true := by
  decide +kernel

#print axioms table_shape"""
    return '\n'.join(lines+['', shape, 'end Erdos151.Cap21.Paired.FirstScreen', ''])


def vertex(code, p):
    i, j = p
    rows = archived(f"First{code}_177", f"First{code}_{i}_{j}_177")
    return sum(n for n, r, _, _ in rows if r == "last"), rows


def replay(box, score, first, cuts):
    assert len(cuts) == 9
    bands = list(zip(*(envelope(box, score, first, c) for c in cuts)))
    counts, union, gaps = [], set(), []
    previous = []
    for code in FLAGS:
        polygon = [(i, j) for i, j, _ in OLD[code]["vertices"]]
        old = {p for p in layer_grid() if weights(p, polygon)}
        points = {p: vertex(code, p) for p in VERTICES[code]}
        yes, no = set(), set()
        for p in sorted(old):
            # For every first type there is a bound, possibly a different
            # price for each score. At scores 12 and 13 the first row itself
            # has excess >= 12 and forces positive high support.
            gaps_at_p = [max(gap(row, p) for row in band) for z, band in zip(SCORES, bands)
                         if z <= 11 or code[1] == "1"]
            if min(gaps_at_p) > 0:
                no.add(p)
                gaps.append(min(gaps_at_p))
            parts = weights(p, list(points))
            if not parts:
                continue
            den = lcm(*(points[v][0] for _, v in parts))
            rows = [(k*(den//points[v][0])*n, role, d, label)
                    for k, v in parts for n, role, d, label in points[v][1]]
            size = den*sum(k for k, _ in parts)
            validate(rows, size, p, code, True)
            assert mass(rows)[ROOTS[code[1]]] >= size
            yes.add(p)
        assert yes == old-no and set(points) <= yes
        previous.append(len(old))
        counts.append(len(yes))
        union.update(yes)
    assert previous == [14, 11, 111, 67] and counts == [10, 10, 51, 52]
    assert len(union) == 52 and len(gaps) == 80
    print("177 first deletion, 2267 first types, 34 scores, 9 prices, minimum gap", min(gaps))
    print("177 forks 00/01/10/11", counts, "123/203 witnessed, 80 excluded, 52 pairs remain.")
    return table_text(bands)


# Optional regeneration only. Optimisation proposes a basis or a price.
# Neither the status nor a floating-point margin is used in replay.
def initial_pool(pack):
    roles, data, labels = pack[4:]
    source = {(r, *a[:6], sum(a[6:]), *v) for code in FLAGS
              for i, j, _ in OLD[code]["vertices"] for _, r, a, v in witness(code, i, j)}
    return seed(pack) | np.array([(ROLES[r], *a[:6], sum(a[6:]), *v) in source
                                  for r, a, v in zip(roles, data, labels)])


def price_search(box, score, first, keep, p, lo, hi, layers):
    """Find a single sparse price across a range of possible first scores.
    For each score use separate caps on stay, later pre, last, first.
    The idle cap is common. Add violated columns until all caps hold.
    """
    from scipy.optimize import linprog

    A, T, eq, _, roles, _, _ = box
    levels = hi-lo+1
    size = 4*levels+1
    level = np.clip(score-lo, 0, levels-1)
    ok = (score <= hi) | (roles == 3)
    ix = np.flatnonzero(first & (score >= lo) & (score <= hi))
    index = np.where(roles == 3, 4*levels, 4*level+roles)
    group = np.r_[index, 4*level[ix]+3]
    origin = np.r_[np.arange(len(roles)), ix]
    use = np.r_[ok & keep, keep[ix]]
    slots = np.array(layers+[140, 289, 290, 297]+list(range(145, 289)))
    k = len(slots)
    X = A[slots]
    target = T[layer_grid().index(p), slots]
    block = []
    for h in range(levels):
        row = np.r_[-target, np.zeros(size), 1]
        row[k+4*h:k+4*h+4] = [58, 34, 1, 1]
        row[-2] = 83
        block.append(row)
        if h:
            for j in range(3):
                row = np.zeros(k+size+1)
                row[k+4*h+j-4], row[k+4*h+j] = 1, -1
                block.append(row)
    bounds = [(None if eq[j] else 0, None) for j in slots]+[(None, None)]*size+[(1, 1)]
    obj = np.r_[np.where(eq[slots], 0., 1.), np.zeros(size), 0.]
    eye = np.eye(size)
    order = np.argsort(group, kind="stable")
    ends = np.r_[0, np.cumsum(np.bincount(group, minlength=size))]
    for _ in range(160):
        chosen = np.flatnonzero(use)
        rows = np.column_stack([X[:, origin[chosen]].T, -eye[group[chosen]], np.zeros(len(chosen))])
        lp = linprog(obj, A_ub=np.vstack([block, rows]), b_ub=np.zeros(len(block)+len(rows)),
                     bounds=bounds, method="highs-ds")
        if not lp.success:
            raise RuntimeError(lp.message)
        val = lp.x[:k]
        active = np.flatnonzero(val)
        gap = (val[active] @ X[active])[origin]-lp.x[k:-1][group]
        gap[:len(roles)][~ok] = -np.inf
        if gap.max() < 1e-7:
            price = np.zeros(len(A), dtype=np.int64)
            price[slots] = np.rint(val/val.max()*10**10).astype(np.int64)
            return [[int(a), int(price[a])] for a in np.flatnonzero(price)]
        for a, b in zip(ends, ends[1:]):
            items = order[a:b]
            items = items[gap[items] > 1e-7]
            use[items[np.argsort(-gap[items])[:8]]] = True
    raise RuntimeError("price search stalled")


def proposals(box, score, first, keep):
    common = [45, 134, 137, 357, 381]
    return [price_search(box, score, first, keep, *test) for test in [
        ((10, 11), 11, 11, common), ((11, 11), 12, 13, [45, 357, 381]),
        ((3, 10), 13, 13, [45, 137, 381]), ((3, 10), 3, 6, [45, 137, 381]),
        ((3, 10), 7, 9, [45, 137, 381]), ((8, 11), 10, 10, common),
        ((8, 11), 12, 12, common), ((8, 11), 13, 13, common),
        ((1, 9), 10, 11, [25, 45, 381])]]


class NoEnteringColumn(RuntimeError):
    """The floating-point search stalled. This gives no infeasibility result."""


def find_basis(box, keep, score, first, p, root):
    """Require a unit at the fixed root. Treat only class sizes as hard
    during column generation and then reconstruct using the exact rows.
    """
    from scipy.optimize import linprog

    A, T, eq, n, roles, data, labels = box
    rhs = T[layer_grid().index(p)]
    ids = np.flatnonzero(first & (data[:, :4] == root).all(axis=1))
    assert len(ids) == 1
    first_row = np.zeros(len(roles), bool)
    first_row[ids] = True
    keep[ids] = True
    ok = ((roles == 3) | (score <= score[ids[0]])) & (A[-1] >= 0)
    ends = np.r_[0, np.cumsum(np.bincount(roles))]
    target = np.r_[rhs, 1]
    same = np.r_[eq, False]
    mask = np.ones(len(target), bool)
    mask[n+1:n+5] = False
    sign = same & mask
    val = np.r_[target[~same], target[sign], -target[sign]]
    for _ in range(400):
        cols = np.flatnonzero(keep & ok)
        sub = np.vstack([A[:, cols], first_row[cols]])
        soft = np.vstack([sub[~same], sub[sign], -sub[sign]])
        lp = linprog(np.r_[np.zeros(len(cols)), 1],
                     A_ub=-np.column_stack([soft, np.ones(len(soft))]), b_ub=-val,
                     A_eq=np.column_stack([sub[~mask], np.zeros(4)]), b_eq=target[~mask],
                     method="highs-ds")
        if not lp.success:
            raise RuntimeError(lp.message)
        if lp.fun < 1e-8:
            rows = sub[:-1]
            if p == (1, 1):
                # Also retain the M = 22 tail checks on the shared fees.
                penalty = 2*np.isin(roles[cols], (1, 2))*np.maximum(0, data[cols, 4]-8)
                rows = np.vstack((rows, rows[111]-penalty, rows[133]-penalty))
                rhs, eq = np.r_[rhs, -28, -28], np.r_[eq, False, False]
            return reconstruct(rows, rhs, eq, first_row[cols], roles[cols], data[cols], labels[cols])
        dual = np.zeros(len(target))
        dual[~mask] = lp.eqlin.marginals
        a, b = (~same).sum(), sign.sum()
        v = -lp.ineqlin.marginals
        dual[~same] = v[:a]
        dual[sign] = v[a:a+b]-v[a+b:]
        active = np.flatnonzero(dual[:-1])
        error = dual[active] @ A[active]+dual[-1]*first_row
        error[~ok] = -1e9
        if error.max() <= 1e-8:
            raise NoEnteringColumn("no improving column")
        for a, b in zip(ends, ends[1:]):
            ix = a+np.argpartition(error[a:b], -12)[-12:]
            keep[ix[error[ix] > 1e-8]] = True
    raise RuntimeError("basis search stalled")


def small_search(pack, score, first, seconds, live):
    """Optional reweighting on a shortlist, independent of all exclusions."""
    from scipy.optimize import Bounds, LinearConstraint, milp
    from search177 import PairedDomain
    from paired_search import integer_solution

    roles, data, labels = pack[4:]
    source = [x for code in FLAGS for p in VERTICES[code] for x in vertex(code, p)[1]]
    for name in ("Fringe177", "BareFork177"):
        source.extend(archived("ForkSmall177", name))
    pool = {(r, *d[:6], sum(d[6:]), *v) for _, r, d, v in source}
    keep = initial_pool(pack) | (first & (score >= 6))
    keep |= np.array([(ROLES[r], *d[:6], sum(d[6:]), *v) in pool
                      for r, d, v in zip(roles, data, labels)])
    model = PairedDomain(21, 177)
    root = first & (data[:, :4] == ROOTS["0"]).all(axis=1)
    tests = [("FirstBare177", "00", 16, (2, 2)), ("FirstFringe177", "10", 8, (3, 4))]
    if live:
        tests = [("FirstLive177", "10", 64, (3, 4))]
    for name, code, den, p in tests:
        A, T, eq = extend(pack, True, code)[0][:3]
        ids = np.flatnonzero(keep & ((score <= 10) | (roles == 3)) & (A[-1] >= 0))
        # Restore both orientations and the two terminal sides separately.
        ix = np.r_[ids, ids[data[ids, 6] != data[ids, 7]]]
        d = data[ix].copy()
        d[len(ids):, 6:] = d[len(ids):, 6:][:, ::-1]
        role = roles[ix]
        _, b, a, q, _, _, left, right = d.T
        parity = np.array([a*(role < 3), q*(role < 3), (b-a)*(role == 3),
                           (d[:, 0]-q)*(role == 3), left, right])
        side = model.deficiency[35, d[:, 6:]]*((role == 0) | (role == 3))[:, None]
        block = np.vstack((A[:, ix], root[ix], side.T, parity))
        X = np.pad(block, ((0, 0), (0, 6)))
        X[-6:, -6:] = -2*np.eye(6, dtype=int)
        target = np.r_[T[layer_grid().index(p)], 1, 0, 0, np.zeros(6, int)]*den
        equal = np.r_[eq, False, False, False, np.ones(6, bool)]
        unit = np.ones(X.shape[1], int)
        whole = (labels[ix, 1] > 0) if live else root[ix]
        unit[:len(ix)] += (den-1)*((role == 2) | whole)
        mask = X.any(axis=1) | (target != 0)
        if live:
            upper = np.r_[np.array([58, 35, 1, 83])[role]*den, [5000*den]*6]//unit
            count = integer_solution(X[mask]*unit, target[mask], equal[mask], upper, "cp", seconds)*unit
        else:
            limits = LinearConstraint(X[mask]*unit, target[mask], np.where(equal[mask], target[mask], np.inf))
            lp = milp(np.zeros(len(unit)), integrality=1, bounds=Bounds(0, np.inf), constraints=limits,
                      options={"time_limit": seconds, "mip_rel_gap": 100})
            if lp.x is None:
                raise RuntimeError(lp.message)
            count = np.rint(lp.x).astype(int)*unit
        rows = [(int(v), ROLES[role[i]], d[i].tolist(), labels[ix[i]].tolist())
                for i, v in enumerate(count[:-6]) if v > 0]
        validate(rows, den, p, code, True)
        assert canonical(rows) == canonical(archived("FirstSmall177", name))
        print("Reconstructed", name)


def regenerate(pack, score, first):
    keep = initial_pool(pack)
    cuts = proposals(extend(pack, True, "11")[0], score, first, keep)
    for code in ("10", "00", "11", "01"):
        box = extend(pack, True, code)[0]
        for p in VERTICES[code]:
            rows, den = find_basis(box, keep, score, first, p, ROOTS[code[1]])
            orig, expected = vertex(code, p)
            assert den == orig and canonical(rows) == canonical(expected)
            assert mass(rows)[ROOTS[code[1]]] >= den
    print("Reconstructed all 13 first-deletion vertices.")
    return cuts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", type=Path, help="re-solve prices and vertices, new JSON path")
    parser.add_argument("--small", action="store_true", help="re-solve the two small HiGHS examples")
    parser.add_argument("--integral-live", action="store_true", help="re-solve the CP-SAT example")
    parser.add_argument("--seconds", type=int, default=60, help="time per optional small proposal")
    args = parser.parse_args()
    diagnostics()
    pack = matrix()
    score, first = domain(pack)
    if args.small:
        small_search(pack, score, first, args.seconds, False)
    if args.integral_live:
        small_search(pack, score, first, args.seconds, True)
    cuts = regenerate(pack, score, first) if args.regenerate else json.loads(CUTS.read_text())
    table = replay(extend(pack, True, "11")[0], score, first, cuts)
    assert table == TABLE.read_text()
    if args.regenerate:
        with args.regenerate.open("x") as out:
            out.write("[\n"+",\n".join("  "+json.dumps(c, separators=(",", ":")) for c in cuts)+"\n]\n")
