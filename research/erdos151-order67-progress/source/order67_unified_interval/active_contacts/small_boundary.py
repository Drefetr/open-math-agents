"""Exact small marked cut check for Boundary.md. Run with assertions on."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial, prod


def canonical(g):
    # Rows are A vertices, columns are O vertices. Permute equal-size
    # lines on one side and sort the other. Every output is a relabelling.
    def ordered(rows):
        return tuple(sorted(rows, key=lambda r: (len(r), r)))

    def transpose(rows):
        return tuple(tuple(i for i, r in enumerate(rows) if j in r)
                     for j in range(max(map(max, rows)) + 1))

    def cost(rows):
        return prod(factorial(n) for n in Counter(map(len, rows)).values())

    g = ordered(g)
    h = ordered(transpose(g))
    switched = cost(g) > cost(h)
    if switched:
        g = h
    groups = defaultdict(list)
    for row in g:
        groups[len(row)].append(row)
    choices = product(*(permutations(block) for block in groups.values()))
    f = max(ordered(transpose(tuple(r for b in blocks for r in b)))
            for blocks in choices)
    return f if switched else transpose(f)


def patterns():
    previous = {((0,),)}
    for c in range(2, 10):
        current = set()
        for g in previous:
            n = max(map(max, g)) + 1
            for i, row in enumerate(g + ((),)):
                for j in range(n + int(bool(row))):
                    if j in row:
                        continue
                    child = g[:i] + (tuple(sorted(row + (j,))),) + g[i+1:]
                    if c < 9 or max(map(len, child)) <= 5:
                        current.add(canonical(child))
        previous = current
        if c >= 5:
            yield c, current


def choices(labels):
    # A label is one AA or OO edge. It creates all corresponding
    # conflict edges at once. Drop triangle-producing choices.
    keys = list(labels)

    def visit(i, used, pairs, adj):
        if i == len(keys):
            yield used, pairs
            return
        yield from visit(i + 1, used, pairs, adj)
        e = keys[i]
        if any(adj.get(x, 0) & adj.get(y, 0) for x, y in labels[e]):
            return
        new = adj.copy()
        for x, y in labels[e]:
            new[x] = new.get(x, 0) | (1 << y)
            new[y] = new.get(y, 0) | (1 << x)
        yield from visit(i + 1, used + [e], pairs + labels[e], new)

    yield from visit(0, [], [], {})


def components(n, pairs):
    # Opposite signs along pairs. Odd components forced to zero.
    adj = [[] for _ in range(n)]
    for x, y in pairs:
        adj[x].append(y)
        adj[y].append(x)
    sign = [None] * n
    k = 0
    for i in range(n):
        if sign[i] is not None:
            continue
        seen = [i]
        k += 1
        sign[i] = k
        odd = False
        for v in seen:
            for w in adj[v]:
                if sign[w] is None:
                    sign[w] = -sign[v]
                    seen.append(w)
                elif sign[w] == sign[v]:
                    odd = True
        if odd:
            k -= 1
            for w in seen:
                sign[w] = 0
    return sign, k


def failed_labels(c, x_edges, oo, t):
    # Bit 1 = positive OO label. Test all crossing sign choices,
    # taking nonzero signs on all bipartite AAO components.
    signs, k = components(c, x_edges)
    remaining = set(range(1 << len(t)))
    for free in product((-1, 1), repeat=k):
        s = [0 if not v else free[abs(v)-1] * (1 if v > 0 else -1)
             for v in signs]
        need_plus = need_minus = 0
        for j, e in enumerate(t):
            for u, v in oo[e]:
                if max(s[u], s[v]) <= 0:
                    need_plus |= 1 << j
                if min(s[u], s[v]) >= 0:
                    need_minus |= 1 << j
        remaining = {r for r in remaining if (~r & need_plus) or (r & need_minus)}
        if not remaining:
            break
    return remaining


def some_completion_fails(n, oo, t, failed):
    # OO restricted to the boundary. Missing labels from oo are
    # prohibited. Edges that never label a pair are free.
    opt = sorted(set(combinations(range(n), 2)) - set(oo))
    for mask in range(1 << len(opt)):
        graph = t + [e for i, e in enumerate(opt) if mask >> i & 1]
        if any(set(combinations(q, 2)) <= set(graph)
               for q in combinations(range(n), 4)):
            continue
        tris = [tuple(graph.index(e) for e in combinations(q, 2))
                for q in combinations(range(n), 3)
                if set(combinations(q, 2)) <= set(graph)]
        for b in range(1 << len(graph)):
            if (b & ((1 << len(t))-1)) in failed:
                continue
            if all(len({(b >> i) & 1 for i in tri}) == 2 for tri in tris):
                break
        else:
            return True
    return False


def check(g, c):
    cells = [(i, j) for i, row in enumerate(g) for j in row]
    row = tuple(sorted(map(len, g), reverse=True))
    col = tuple(sorted(Counter(j for i, j in cells).values(), reverse=True))
    # See the two large-star reductions in Boundary.md.
    if row[0] >= c-1 or col[0] >= c-2:
        return
    aa, oo = defaultdict(list), defaultdict(list)
    for v, (i, j) in enumerate(cells):
        for w, (k, l) in enumerate(cells[:v]):
            if i == k:
                oo[l, j].append((w, v))
            if j == l:
                aa[k, i].append((w, v))
    for t, y_edges in choices(oo):
        if not y_edges:
            continue
        # An occupied rectangle cannot have both diagonally
        # specified same-side edges (the two together give a K4).
        allowed = {e: p for e, p in aa.items()
                   if not any(all(cell in cells for cell in product(e, f))
                              for f in t)}
        if components(c, y_edges + sum(allowed.values(), []))[1]:
            continue
        for _, x_edges in choices(allowed):
            if not x_edges or len(x_edges) + len(y_edges) < c:
                continue
            if components(c, x_edges + y_edges)[1]:
                continue
            failed = failed_labels(c, x_edges, oo, t)
            if not failed:
                continue
            x, y = len(x_edges), len(y_edges)
            assert c in (8, 9)
            assert len(col) <= 5 and col[0] >= 5
            if c == 8:
                assert row == (4, 1, 1, 1, 1) and col == (5, 1, 1, 1)
                assert (x, y) == (5, 4)
                assert sorted(Counter(u for e in t for u in e).values()) == [2]*4
                for r in failed:
                    for i, j in combinations(range(4), 2):
                        if set(t[i]) & set(t[j]):
                            assert ((r >> i) ^ (r >> j)) & 1
            bad = some_completion_fails(len(col), oo, t, failed)
            if bad:
                assert c == 9 and col == (5, 4) and (x, y) == (8, 2)
            yield x, y, bad


def links():
    # A nonbipartite triangle-free link has an induced 5- or 7-cycle.
    for n in range(5, 8):
        for length in range(5, n+1, 2):
            extra = [(i, j) for i, j in combinations(range(n), 2) if j >= length]
            for mask in range(1 << len(extra)):
                edges = [(i, (i+1) % length) for i in range(length)]
                edges.extend(e for i, e in enumerate(extra) if mask >> i & 1)
                graph = {frozenset(e) for e in edges}
                if any(all(frozenset(e) in graph for e in combinations(q, 2))
                       for q in combinations(range(n), 3)):
                    continue
                cuts = [{(i, j) for i, j in edges if ((b >> i) ^ (b >> j)) & 1}
                        for b in range(1 << (n-1))]
                good = [c for c in cuts if len(c) >= len(edges)-1]
                assert good
                if n <= 6:
                    assert set.union(*good) == set(edges)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    links()
    for c, tables in patterns():
        counts = Counter(r for g in tables for r in check(g, c))
        print(c, len(tables), sorted(counts.items()), flush=True)
