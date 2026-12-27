"""Exact support forks and the eight-edge cut at (94,35,-20).

The default replay has no solver. Prices exclude sharp profiles, not
arbitrary fitted bids. The positive assignments separately obstruct
every price of the extended checker, as proved in ForkObstruction177.
"""
import argparse
import json
from math import lcm
from pathlib import Path

import numpy as np

from live177 import archived, split_counts, stage_counts
from paired_search import ROLES
from search_exact177 import BANDS, SMALL, canonical, layer_grid, reconstruct
from search_shared177 import CUTS, VERTICES, area, corner, excluded, matrix, mixture, passed

ARCHIVE = Path(__file__).with_name("fork_cuts177.json")
FLAGS = ("00", "01", "10", "11")
STAGES = {"support": ([27, 21, 235, 126], 236), "outside": ([14, 11, 111, 67], 111)}


def extend(pack, outside, code):
    A, targets, eq, n, roles, data, labels = pack
    m, b, _, q, e, B, l, r = data.T
    loss, v, j, h = labels.T
    g = l+r-m+q-2*(b-loss)
    stay = roles == 0
    gone = (roles == 1) | (roles == 2)
    grid = np.array(layer_grid())
    rows, rhs = [], []
    if outside:
        # In the first light count row S vanishes. Recover the original
        # slack before any deductions for seven-neighbour deficits.
        light = stay & (v == 0) & (q == 8)
        capacity = stay*(g+j-8*v-h)
        slack = A[0]-2*((~light)*capacity+gone*np.maximum(0, e-11))
        for count, sel in zip(grid.T, (light, stay & (v == 0) & (g <= 8))):
            for pick in (sel, sel | (stay & (v == 0) & (g > q-4))):
                rows.append((~pick)*capacity+pick*(2*q-g-8))
                rhs.append(8*count)
            for t in range(22):
                rows.append((~sel)*capacity+sel*(g-8)+slack+2*gone*np.maximum(0, 8+e-t))
                rhs.append((8-2*t)*count)

    fringe, high = map(int, code)
    H = (stay & (v == 0) & (q != 8) & (g <= 8)).astype(int)
    Z = (gone & (e >= 12)).astype(int)
    # At zero support a nonpositive indicator with target zero filters
    # exactly the forbidden columns. See initial_ceiling in ForkDiagnostics177.
    score = 3*(q-8)+2*b-26
    ceiling = 13 if high else 11
    allowed = (roles == 3) | (score <= ceiling)
    first = (roles == 1) & (e == q-8) & (B == b) & (score == ceiling)
    rows.extend([H if fringe else -H, Z if high else -Z, -(~allowed).astype(int)])
    rhs.extend(np.full(len(grid), a) for a in (fringe, high, 0))
    result = (np.vstack((A, rows)), np.column_stack((targets, np.array(rhs).T)),
              np.r_[eq, np.zeros(len(rows), bool)], n, roles, data, labels)
    return result, allowed, first


def support(rows):
    H = Z = P = 0
    for n, role, (m, b, _, q, e, _, l, r), (loss, v, _, _) in rows:
        g = l+r-m+q-2*(b-loss)
        if role == "stay" and not v and q != 8 and g <= 8:
            H += n
        if role in ("pre", "last") and e >= 12:
            Z += n
            P += n*(e-11)
    return H, Z, P


def margins(rows, den, p):
    (a, f, b, z, _, _), _, _ = split_counts(rows, den)
    (_, F, B, S, slack), _, _ = stage_counts(rows, den, True)
    assert z == slack
    over = [sum(n*max(0, 8+d[4]-t) for n, role, d, _ in rows if role in ("pre", "last"))
            for t in range(22)]
    # From t = 21 onwards, all overflows vanish and the cost only rises.
    for wide, (lost, capacity) in enumerate(((f, b), (F, B+S))):
        count = p[wide]*den
        plain = lost+capacity-8*count
        extended = plain
        for n, role, (m, bare, _, q, _, _, l, r), (loss, v, _, _) in rows:
            g = l+r-m+q-2*(bare-loss)
            if role == "stay" and not v and (g > 8 if wide else q != 8):
                extended += n*min(0, 2*(q-g)-8)
        delayed = min((2*t-8)*count+2*o+capacity+z-lost for t, o in enumerate(over))
        yield plain, extended, delayed


def diagnostics():
    assert support(archived("Layers177", "Nested177")) == (8, 0, 0)
    plain, enlarged = [], []
    for p in VERTICES:
        rows = corner(*p)
        den = sum(n for n, role, _, _ in rows if role == "last")
        _, z, penalty = support(rows)
        assert 0 < 2*z == penalty < den
        a, b, _ = map(min, zip(*margins(rows, den, p)))
        if a >= 0:
            plain.append(p)
        if b >= 0:
            enlarged.append(p)
    assert plain == enlarged == [(1, 1)]
    print("Nested177 and all eight old corners fail support. Both outside fees reject 7/8.")


def validate(rows, den, p, code, outside):
    assert passed(rows, den, [p]) == {p}
    H, Z, _ = support(rows)
    assert all(n >= den if flag == "1" else n == 0 for n, flag in zip((H, Z), code))
    if outside:
        assert all(min(t) >= 0 for t in margins(rows, den, p))


def weights(p, vertices):
    if len(vertices) == 2:
        a, b = vertices
        if not area(a, b, p) and a[0] < p[0] < b[0]:
            return [(b[0]-p[0], a), (p[0]-a[0], b)]
    return mixture(p, vertices)


def witness(code, i, j):
    return archived(f"Fork{code}_177", f"Fork{code}_{i}_{j}_177")


def replay(pack, region, archive):
    diagnostics()
    for name, den, code, expected in [
        ("Fringe177", 16, "10", {(3, 4), (4, 4)}),
        ("BareFork177", 64, "00", {(3, 3), (4, 4), (5, 5)}),
    ]:
        rows = archived("ForkSmall177", name)
        assert support(rows) == (int(code[0])*den, 0, 0)
        assert all(n % den == 0 for n, _, _, u in rows if u[1])
        assert [n for n, r, _, _ in rows if r == "last"] == [den]
        assert sum(n for n, r, d, _ in rows if r in ("pre", "last") and d[4] >= 4) == 1
        actual = {p for p in passed(rows, den, layer_grid())
                  if all(min(t) >= 0 for t in margins(rows, den, p))}
        assert actual == expected
        print(name, "denominator", den, "support", code, "remaining pairs", sorted(actual))
    for stage, expected in STAGES.items():
        outside = stage == "outside"
        counts, union = [], set()
        for code in FLAGS:
            data = archive[stage][code]
            sub, _, _ = extend(pack, outside, code)
            no = set().union(*(excluded(sub, c) for c in data["cuts"]))
            del sub
            points = {(i, j): (d, witness(code, i, j) if outside else rec[0])
                      for i, j, d, *rec in data["vertices"]}
            yes = set()
            for p in layer_grid():
                parts = weights(p, list(points))
                if not parts:
                    continue
                den = lcm(*(points[v][0] for _, v in parts))
                rows = [(k*(den//points[v][0])*n, role, d, label)
                        for k, v in parts for n, role, d, label in points[v][1]]
                validate(rows, den*sum(k for k, _ in parts), p, code, outside)
                yes.add(p)
            assert yes == set(region)-no
            assert set(points) <= yes
            counts.append(len(yes))
            union.update(yes)
        assert (counts, len(union)) == expected
        print(f"177 {stage}, forks 00/01/10/11 {counts}, {sum(counts)}/1156 witnessed, "
              f"{len(union)} pairs, {703-len(union)} excluded including the original 414.")


def residual(pack):
    no = set().union(*(excluded(pack, c) for c in json.loads(CUTS.read_text())))
    region = [p for p in layer_grid() if mixture(p, VERTICES)]
    assert len(no) == 414 and set(region) == set(layer_grid())-no
    return region


def hull(points):
    """Monotone chain including the two endpoints of a collinear set."""
    def chain(seq):
        stack = []
        for p in seq:
            while len(stack) >= 2 and area(*stack[-2:], p) <= 0:
                stack.pop()
            stack.append(p)
        return stack
    pts = sorted(points)
    if len(pts) <= 2:
        return pts
    return chain(pts)[:-1]+chain(reversed(pts))[:-1]


def seed(pack):
    _, _, _, _, roles, data, labels = pack
    source = {(r, *d[:6], d[6]+d[7], *u)
              for name, _, _, _ in BANDS+SMALL
              for _, r, d, u in archived("LayerBands177" if name.startswith("Band")
                                         else "Layers177", name)}
    source.update((r, *d[:6], d[6]+d[7], *u) for v in VERTICES for _, r, d, u in corner(*v))
    return np.array([(ROLES[r], *d[:6], d[6]+d[7], *u) in source
                     for r, d, u in zip(roles, data, labels)])


def generate(pack, region, keep, code, outside):
    """Generate columns on demand. No solver status is used as a certificate."""
    from scipy.optimize import linprog

    sub, allowed, first = extend(pack, outside, code)
    A, targets, eq, n, roles, data, labels = sub
    keep |= first
    ids = np.arange(len(eq))
    artificial = (ids < n) | (ids >= len(pack[2]))
    offsets = np.r_[0, np.cumsum(np.bincount(roles))]
    grid = layer_grid()
    no, yes, cuts = set(), {}, []

    def priority(p):
        dist = min((sum((a-b)**2 for a, b in zip(p, q)) for q in yes), default=0)
        return dist, p[1], p[1]-p[0]

    while True:
        vertices = hull(yes)
        remaining = [p for p in region if p not in no and not weights(p, vertices)]
        if not remaining:
            break
        p = max(remaining, key=priority)
        rhs = targets[grid.index(p)]
        seek_first = False
        for _ in range(300):
            cols = np.flatnonzero(keep & allowed if seek_first else keep)
            mat = np.column_stack((A[:, cols], artificial))
            objective = np.r_[np.zeros(len(cols)), 1]
            if seek_first:
                objective = np.r_[-first[cols].astype(float), 0]
                mat[:, -1] = 0
            lp = linprog(objective, A_ub=-mat[~eq], b_ub=-rhs[~eq],
                         A_eq=mat[eq], b_eq=rhs[eq], method="highs-ds")
            if not lp.success:
                raise RuntimeError(lp.message)
            if not seek_first and lp.fun < 1e-7:
                seek_first = True
                continue
            if seek_first and lp.fun < -1e-10:
                R, T, E = A[:, cols], rhs, eq
                if p == (1, 1) and code[1] == "1":
                    # Strengthen only the proposal to match the finite Lean
                    # tail checks at 22 without the trigger overflow.
                    penalty = 2*np.isin(roles[cols], (1, 2))*np.maximum(0, data[cols, 4]-8)
                    assert n == 140 and T[111] == T[133] == -26
                    R = np.vstack((R, R[111]-penalty, R[133]-penalty))
                    T, E = np.r_[T, -28, -28], np.r_[E, False, False]
                rows, den = reconstruct(R, T, E, first[cols], roles[cols], data[cols], labels[cols])
                validate(rows, den, p, code, outside)
                yes[p] = den, rows
                break
            dual = np.zeros(len(rhs))
            dual[eq], dual[~eq] = lp.eqlin.marginals, -lp.ineqlin.marginals
            active = np.flatnonzero(dual)
            error = dual[active] @ A[active]
            if seek_first:
                error += first
            if error.max() <= 1e-7:
                if seek_first:
                    raise RuntimeError(f"Missing first-step proposal at {code} {p}")
                v = np.rint(dual*10**9).astype(np.int64)
                cut = [[int(a), int(v[a])] for a in np.flatnonzero(v)]
                gaps = excluded(sub, cut)
                assert p in gaps
                no.update(gaps)
                cuts.append(cut)
                break
            for lo, hi in zip(offsets, offsets[1:]):
                ix = lo+np.argpartition(error[lo:hi], -12)[-12:]
                keep[ix[error[ix] > 1e-7]] = True
        else:
            raise RuntimeError(f"Column generation stalled at {code} {p}")
    result = []
    for i, j in vertices:
        den, rows = yes[i, j]
        if outside:
            assert canonical(rows) == canonical(witness(code, i, j))
        result.append([i, j, den] if outside else [i, j, den, rows])
    print("Generated", code, len(cuts), "cuts and", len(result), "vertices", flush=True)
    return dict(cuts=cuts, vertices=result)


def regenerate(pack, region):
    archive = {}
    for stage in STAGES:
        keep = seed(pack)
        results = {code: generate(pack, region, keep, code, stage == "outside")
                   for code in ("01", "11", "00", "10")}
        archive[stage] = {code: results[code] for code in FLAGS}
    return archive


def serialize(archive):
    def block(data):
        return ",\n".join('      "'+key+'": [\n'+
                          ",\n".join("        "+json.dumps(row, separators=(",", ":"))
                                      for row in items)+"\n      ]" for key, items in data.items())
    return "{\n"+",\n".join('  "'+stage+'": {\n'+",\n".join(
        '    "'+code+'": {\n'+block(data)+"\n    }" for code, data in forks.items())+
        "\n  }" for stage, forks in archive.items())+"\n}\n"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", type=Path, help="optional SciPy and SymPy search, new output path")
    args = parser.parse_args()
    pack = matrix()
    region = residual(pack)
    archive = regenerate(pack, region) if args.regenerate else json.loads(ARCHIVE.read_text())
    replay(pack, region, archive)
    if args.regenerate:
        with args.regenerate.open("x") as out:
            out.write(serialize(archive))
