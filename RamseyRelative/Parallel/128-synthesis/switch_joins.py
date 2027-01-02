"""Finite checks for SwitchJoins.md. Run with assertions enabled."""
from itertools import combinations, product
from fractions import Fraction
from cut_rewiring import edge, powers, rank, conflicts
from private_cuts import graph, move
from marked_chords import ring


def classes(v, e, x, y, cap):
    n, _, marks = graph(v, e)
    w = v - {x, y}
    d = n[x] & n[y]
    a, b = n[x] & w - d, n[y] & w - d
    p = a | b
    ties = {edge(i, j) for i in a for j in b & n[i]
            if not {edge(i, j), edge(x, i), edge(y, j)} <= marks
            or n[i] & n[j] & (p | d)}
    common = {}
    for i in d:
        if (edge(i, x) in marks) != (edge(i, y) in marks):
            common[i] = min(n[i] & p)
            ties.update(edge(r, s) for r, s in combinations(n[i] & p, 2))
    internal = {u for u in e if u <= a or u <= b}
    persistent = {u for u in internal if set.intersection(w, *(n[i] for i in u))}
    bad = conflicts(v, e)
    for t in powers(w):
        if len(t) < cap-1 or any(u <= t for u in bad):
            continue
        items = [{u-{z} for u in bad if z in u and u-{z} <= t} for z in (x, y)]
        if len(t) == cap:
            if items[0] & items[1]:
                continue
            reps = []
            for row in items:
                u = min(row, key=sorted)
                if u in persistent:
                    ties.add(u)
                reps.append(min(u & p) if u & p else common[min(u)])
            if len(set(reps)) == 2:
                ties.add(edge(*reps))
        elif edge(x, y) not in e-marks and not (y in n[x] and t & d):
            blockers = items[0] | items[1]
            if blockers <= persistent:
                ties.add(min(blockers, key=sorted))
    groups = [{i} for i in p]
    for u in ties:
        hit = set.union(*(g for g in groups if g & u))
        groups = [g for g in groups if not g & u] + [hit]
    return a, b, d, groups


def records(n, r, cover, a, b, d, groups):
    paths = {i: [] for i in r}
    for t in cover:
        paths[t].append(edge(t, t))
        for u in n[t] & r:
            paths[u].append(edge(t, u))
            for i in n[u] & r - {t}:
                paths[i].append(frozenset((t, u, i)))
    rec = {p for i in d & r for p in paths[i]}
    for g in groups:
        rec.update(p | q for i in g & a & r for j in g & b & r
                   for p in paths[i] for q in paths[j])
    return rec


def rounding(n, r, cover, rec):
    if not rec:
        return
    # Feasible nonuniform weights, scaled by the lightest physical record.
    w = {i: 1 + i % 5 for i in r}
    m = min(sum(w[i] for i in p) for p in rec)
    w = {i: Fraction(w[i], m) for i in r}
    layers = [{i: w[i] for i in cover}]
    for _ in range(2):
        last = layers[-1]
        layers.append({i: min([last.get(i, 100)] +
                              [last[j]+w[i] for j in n[i] & last.keys()])
                       for i in r})
    ends = sorted({Fraction(0), Fraction(1, 2)} |
                  {t for layer in layers for i, val in layer.items()
                   for t in (val-w[i], val) if 0 < t < Fraction(1, 2)})
    avg = 0
    for lo, hi in zip(ends, ends[1:]):
        t = (lo+hi)/2
        cut = {i for layer in layers for i, val in layer.items() if val-w[i] < t <= val}
        assert all(cut & p for p in rec)
        avg += 2*(hi-lo)*len(cut)
    assert avg <= 4*sum(w.values())


def compact(n, r, cover, a, b, d, groups):
    """Return a physical cut and the new x-row. Assumes a valid fixed cover."""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    if not r:
        return set(), set()
    idx = {v: i for i, v in enumerate(sorted(r))}
    size = len(r)
    rows, cols, vals, rhs = [], [], [], []

    def add(bound, *terms):
        for col, val in terms:
            rows.append(len(rhs))
            cols.append(col)
            vals.append(val)
        rhs.append(bound)

    for v, j in idx.items():
        if v in cover:
            add(0, (size+j, 1), (j, -1))
        for i in (size, 2*size):
            add(0, (i+size+j, 1), (i+j, -1))
            for u in n[v] & r:
                add(0, (i+size+j, 1), (i+idx[u], -1), (j, -1))
        if v in d:
            add(-1, (3*size+j, -1))
    for col, g in enumerate(groups, 4*size):
        for v in g & r:
            add(0 if v in a else -1, (3*size+idx[v], -1), (col, 1 if v in a else -1))
    width = 4*size+len(groups)
    mat = coo_matrix((vals, (rows, cols)), shape=(len(rhs), width))
    ans = linprog([1]*size+[0]*(width-size), A_ub=mat, b_ub=rhs, bounds=(0, 1))
    assert ans.success
    w = {v: Fraction(str(max(0., float(ans.x[j])))) for v, j in idx.items()}
    layers = [{v: w[v] for v in cover}]
    for _ in range(2):
        last = layers[-1]
        layers.append({v: min([last.get(v, 1)] +
                              [last[u]+w[v] for u in n[v] & last.keys()])
                       for v in r})
    def minimum(side):
        return min([Fraction(1)] + [layers[-1][v] for v in side & r])
    scale = min([minimum(d)] + [minimum(g & a)+minimum(g & b) for g in groups])
    assert scale > 0
    half = scale/2
    events = {}
    for layer in layers:
        for v, dist in layer.items():
            lo, hi = max(0, dist-w[v]), min(half, dist)
            if lo < hi:
                events.setdefault(lo, []).append((v, 1))
                events.setdefault(hi, []).append((v, -1))
    counts = dict.fromkeys(r, 0)
    cost, best, start = 0, size+1, 0
    for t in sorted(set(events) | {0}):
        if t == half:
            break
        for v, delta in events.get(t, []):
            cost -= counts[v] > 0
            counts[v] += delta
            cost += counts[v] > 0
        if cost < best:
            best, start = cost, t
    cut = {v for layer in layers for v, val in layer.items() if val-w[v] <= start < val}
    assert len(cut) == best and scale*best <= 4*sum(w.values())
    near = cover-cut
    for _ in range(2):
        near = near | (set().union(*(n[v] for v in near)) & (r-cut))
    row = d & (r-cut)
    for g in groups:
        row |= g & (b if near & g & a else a) & (r-cut)
    assert not near & row
    return cut, row


def check(v, e, pairs):
    n, _, marks = graph(v, e)
    cap = rank(v, e)
    flips = installs = tests = 0
    for x, y in pairs:
        a, b, d, groups = classes(v, e, x, y, cap)
        options = []
        for bits in product(range(2), repeat=len(groups)):
            f = set().union(*(g for bit, g in zip(bits, groups) if bit))
            out = move(e, x, y, f)
            adj, _, new = graph(v, out)
            assert len(new) <= len(marks) and rank(v, out) <= cap
            flips += 1
            options.append(adj[x])
        for z in v-{x, y}:
            r = v-{x, y, z}
            link = n[z] & r
            for cover in powers(link):
                # Include isolates because this control need not minimize marks.
                if any(not n[i] & link for i in link-cover):
                    continue
                if any(len(p & cover) != 1 for p in e if p <= link):
                    continue
                rec = records(n, r, cover, a, b, d, groups)
                rounding(n, r, cover, rec)
                if rec and tests % 5 == 0:
                    removed, chosen = compact(n, r, cover, a, b, d, groups)
                    assert all(p & removed for p in rec)
                    assert any(chosen == row & (r-removed) for row in options)
                for cut in powers(r):
                    tests += 1
                    rem = r-cut
                    near = cover-cut
                    for _ in range(2):
                        near = near | (set().union(*(n[i] for i in near)) & rem)
                    valid = {frozenset(row & rem) for row in options if not row & near}
                    assert bool(valid) == all(cut & p for p in rec)
                    for row in valid:
                        joined = {p for p in e if p <= rem}
                        joined.update(edge(i, j) for i in cover-cut for j in row)
                        graph(rem, joined)
                        assert rank(rem, joined) < cap
                        installs += 1
    return flips, tests, installs


def control(m):
    x, y, z = 0, 1, 2
    a = set(range(3, 3+m))
    b = {i+m for i in a}
    p = set(range(3+2*m, 4+3*m))
    q = {i+m+1 for i in p}
    r = a | b | p | q
    e = {edge(i, j) for i, row in enumerate((a | p, b | q, a | b)) for j in row}
    v = r | {x, y, z}
    n = graph(v, e)[0]
    assert all(len(n[i] & n[z]) == m for i in (x, y))
    f = a | (q-{min(q)})
    out = move(e, x, y, f)
    adj = graph(v, out)[0]
    assert all(len(n[i]) == len(adj[i]) for i in v)
    assert not adj[x] & adj[z]
    assert rank(v, e) == rank(v, out) == len(r)
    assert rank(r, {edge(i, j) for i in adj[z] for j in adj[x]}) == 2*m+2


if __name__ == '__main__':
    v, e = ring(False)
    print('Switches, deletion tests, installations:', check(v, e, combinations(v, 2)))
    e = {edge(0, j) for j in range(2, 6)}
    e.update(edge(i, j) for i, j in [(2, 3), (3, 4), (4, 5), (3, 6), (4, 6),
                                     (2, 7), (5, 8), (6, 9)])
    print('Guarded path:', check(set(range(10)), e, [(0, 1)]))
    for m in range(1, 4):
        control(m)
    print('Degree-preserving controls passed.')
