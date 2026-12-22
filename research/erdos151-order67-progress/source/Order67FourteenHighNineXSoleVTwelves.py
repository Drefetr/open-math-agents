"""Necessary rooted high projections for nine X and a sole V, all XII."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
import argparse

X = tuple(range(9))
V, *GENERIC = range(9, 14)
G = tuple(GENERIC)
SIZE = 14
ALL = (1 << SIZE) - 1
XM = (1 << 9) - 1
A, B, C, D, T = (3, 7), (2, 7), (5, 6), (4, 6), (5, 5)
# (X width, choose V, other selected (high degree, low degree) types)
FORMS = {
    'R': (3, True, (A, C)), 'B': (4, False, (A, C)),
    'B9': (4, False, (B, C)), 'BD': (4, False, (A, D)),
    'AAA': (3, False, (A, A, A)), 'T': (5, False, (T,)),
    'N': (4, True, (C,)), 'G': (5, False, (C,)),
    'D': (5, False, (D,)), 'M': (4, False, (A, A)),
    'L': (5, False, (A,)), 'Z': (6, False, ())
}
MARK = X[-1]


def mask(nodes):
    return sum(1 << i for i in nodes)


def vertices(m):
    while m:
        bit = m & -m
        yield bit.bit_length() - 1
        m ^= bit


def toggle(adj, u, v):
    adj[u] ^= 1 << v
    adj[v] ^= 1 << u


def complete_generic(adj, edges, i=0):
    if i == len(edges):
        yield tuple(adj)
        return
    u, v = edges[i]
    yield from complete_generic(adj, edges, i + 1)
    if not adj[u] & adj[v]:
        toggle(adj, u, v)
        yield from complete_generic(adj, edges, i + 1)
        toggle(adj, u, v)


def complete_weak(adj, needs, generic, edges):
    if not needs:
        yield from complete_generic(adj, edges)
        return
    u = min(needs)
    count = needs[u]
    after = {v: n for v, n in needs.items() if v != u}
    eligible = tuple(v for v in tuple(after) + generic if not adj[u] & adj[v])
    for links in combinations(eligible, count):
        if any(adj[v] & ((1 << u) | mask(links)) for v in links):
            continue
        for v in links:
            toggle(adj, u, v)
        todo = {v: n - (v in links) for v, n in after.items() if n > (v in links)}
        yield from complete_weak(adj, todo, generic, edges)
        for v in links:
            toggle(adj, u, v)


def columns(mode, k, left_v, n_generic, delta, grade, degree_sum):
    for v in (None,) if left_v else (0, 1):
        if mode == 'L' and v != 1:
            continue
        for xs in combinations_with_replacement(range(3), 8 - k):
            if sum(xs) + 2 + (v or 0) > degree_sum:
                continue
            for gs in combinations_with_replacement(range(4), n_generic):
                right = xs + (2,) + (() if left_v else (v,)) + gs
                if sum(right) != degree_sum:
                    continue
                e = sum(max(0, d - 2) for d in right)
                s = sum(max(0, 2 - d) for d in right)
                if e <= grade - 60 and s <= 4 - delta:
                    yield right


def root_graphs(mode):
    k, left_v, picked = FORMS[mode]
    aux, generic = G[:len(picked)], G[len(picked):]
    left = X[:k] + ((V,) if left_v else ()) + aux
    right = X[k:] + (() if left_v else (V,)) + generic
    h = (2,) * k + ((1,) if left_v else ()) + tuple(row[0] for row in picked)
    b = 10 * k + (9 if left_v else 0) + sum(sum(row) for row in picked)
    delta = sum(8 - row[1] for row in picked)
    root_s = mask(left)
    pairs = tuple(combinations(range(len(right)), 2))
    for target in columns(mode, k, left_v, len(generic), delta, b, sum(h)):
        needs = {v: (1 if v == V else 2) - d for v, d in zip(right, target)
                 if v not in generic and d < (1 if v == V else 2)}
        residual = list(target)
        adj = [0] * SIZE
        edges = tuple(combinations(generic, 2))

        def put(i, row):
            for j in row:
                toggle(adj, left[i], right[j])

        def residual_rows(i, prev):
            if i == len(h):
                yield from complete_weak(adj, needs, generic, edges)
                return
            most = len(h) - i - 1
            pool = tuple(j for j, d in enumerate(residual) if d)
            forced = tuple(j for j in pool if residual[j] > most)
            optional = tuple(j for j in pool if j not in forced)
            if len(forced) > h[i]:
                return
            for extra in combinations(optional, h[i] - len(forced)):
                row = tuple(sorted(forced + extra))
                if i > k and not left_v and picked[i-k] == picked[i-k-1] and row < prev:
                    continue
                if mode == 'L' and V not in tuple(right[j] for j in row):
                    continue
                put(i, row)
                for j in row:
                    residual[j] -= 1
                yield from residual_rows(i+1, row)
                for j in row:
                    residual[j] += 1
                put(i, row)

        eligible = tuple(pair for pair in pairs if all(target[j] for j in pair))
        for rows in combinations_with_replacement(eligible, k):
            for row in rows:
                for j in row:
                    residual[j] -= 1
            if min(residual) >= 0 and max(residual) <= len(h)-k:
                for i, row in enumerate(rows):
                    put(i, row)
                for graph in residual_rows(k, ()):
                    yield graph, root_s
                for i, row in enumerate(rows):
                    put(i, row)
            for row in rows:
                for j in row:
                    residual[j] += 1


def low_labels(h):
    if h == 5:
        return (5, 6)
    return (max(c for c in range(8) if c + h <= 11 and (c + h < 11 or c == 6)),)


@cache
def templates(gh, gc, mode):
    h = (2,) * 9 + (1,) + gh
    c = (8,) * 10 + gc
    b = tuple(x + y for x,y in zip(h,c))
    pure = mask(i for i in range(SIZE) if i <= V or (b[i], c[i]) in ((10, 7), (11, 6)))
    forms = tuple(FORMS.values())
    forms = forms[tuple(FORMS).index(mode):]
    rows = []
    for k, v, generic in forms:
        for gs in combinations(G, len(generic)):
            if sorted((h[u], c[u]) for u in gs) != sorted(generic):
                continue
            aux = mask(gs) | ((1 << V) if v else 0)
            d = sum(8-x[1] for x in generic)
            raw = 10*k + 9*v + sum(sum(x) for x in generic) - 60
            cover = 27 + 2*k
            for xs in combinations(X, k):
                rows.append((mask(xs) | aux, d, raw, cover))
    return tuple(rows), pure


def choices(adj, root, gh, gc, mode):
    rows, pure = templates(gh, gc, mode)
    out = [[] for _ in X]
    for s, d, raw, cover in rows:
        if any(adj[i] & s for i in vertices(s)):
            continue
        off = ALL ^ s
        possible = tuple(i for i in vertices(XM & off)
                         if not adj[i] & off and (i != MARK or s == root))
        if not possible:
            continue
        cross = tuple((i, (adj[i] & s).bit_count()) for i in vertices(off))
        sigma = sum(max(0, 2-x) for _, x in cross)
        excess = sum(max(0, x-2) for _, x in cross)
        low = min(4-d-sigma, raw-excess)
        if low < 0:
            continue
        sv = 0 if s & 1 << V else 2 - (adj[V] & s).bit_count()
        # Slack allows at most one saturated-X contact through retained lows.
        weak = mask(i for i, x in cross if i in X and x <= 1 + low)
        for i in possible:
            out[i].append((s, d, low, sv, cover, weak))
    return out, pure


def compatible(i, a, j, b, pure):
    shared = (a[0] & b[0] & pure).bit_count()
    return ((not a[0] & 1 << j or shared <= 2 + a[2]) and
            (not b[0] & 1 << i or shared <= 2 + b[2]))


def joint(left, pure, cap, seen=(), deficit=0, short=0):
    low_d = deficit + sum(min(row[1] for row in rows) for rows in left.values())
    low_s = short + sum(min(row[3] for row in rows) for rows in left.values())
    if 18 + low_d + max(0, low_s-8) > cap:
        return
    if any(16 + low_d - row[1] + max(0, low_s - row[3] - 8) > row[4]
           for _, row in seen):
        return
    if not left:
        yield seen
        return
    i = min(left, key=lambda v: len(left[v]))
    for row in left[i]:
        after = {j: tuple(other for other in rows if compatible(i, row, j, other, pure))
                 for j, rows in left.items() if j != i}
        if all(after.values()):
            yield from joint(after, pure, cap, seen + ((i,row),),
                             deficit+row[1], short+row[3])


EXPECTED = {
    'R': (308010, 308010, 80, 0, 0),
    'B': (59425, 59425, 0, 0, 0),
    'B9': (51645, 51645, 0, 0, 0),
    'BD': (115860, 115860, 4870, 3328, 0),
    'AAA': (74445, 74445, 8895, 34080, 0),
    'T': (21597, 21597, 0, 0, 0),
    'N': (294051, 323229, 0, 0, 0),
    'G': (63564, 68548, 0, 0, 0),
    'D': (116884, 123238, 510, 342, 0),
    'M': (147009, 147009, 7570, 52378, 0),
    'L': (70770, 79812, 12, 72, 0),
}


def check(mode):
    _, _, picked = FORMS[mode]
    counts = Counter()
    for adj, root in root_graphs(mode):
        counts['graph'] += 1
        gh = tuple(adj[j].bit_count() for j in G)
        own_c = tuple(t[1] for t in picked)
        cap = (265-80-sum(own_c)-sum(max(0, 6-h) for h in gh[len(picked):]))//4
        for cg in product(*(low_labels(h) for h in gh[len(picked):])):
            counts['label'] += 1
            opts, pure = choices(adj, root, gh, own_c+cg, mode)
            if not all(opts):
                continue
            counts['local'] += 1
            for sol in joint(dict(enumerate(opts)), pure, cap):
                counts['joint'] += 1
                if not any(a[5] & 1 << j and b[5] & 1 << i
                           for i, a in sol for j, b in sol if i < j):
                    continue
                counts['weak_pair'] += 1
    observed = tuple(counts[k] for k in ('graph', 'label', 'local', 'joint', 'weak_pair'))
    assert observed == EXPECTED[mode], (mode, observed)
    print(mode, observed, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modes', nargs='*')
    args = parser.parse_args()
    for mode in args.modes or EXPECTED:
        if mode not in EXPECTED:
            parser.error(f'unknown root mode: {mode}')
        check(mode)


if __name__ == '__main__':
    main()
