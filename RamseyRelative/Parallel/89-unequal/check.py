"""Finite controls for 89. Standard Python 3 only."""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter


def check(b):
    if not b:
        raise ValueError("failed control")


def join(g, x, y):
    check(x != y and y not in g[x])
    g[x].add(y)
    g[y].add(x)


def add(g, row):
    x = len(g)
    g.append(set())
    for y in row:
        join(g, x, y)
    return x


def circ(n, steps):
    return [{(v + sign*s) % n for s in steps for sign in (-1, 1)} for v in range(n)]


def triangles(g):
    for v, row in enumerate(g):
        check(v not in row)
        for w in row:
            check(v in g[w] and row.isdisjoint(g[w]))


def alpha(g):
    # Include or exclude the largest remaining vertex. No symmetry reduction.
    rows = [sum(1 << w for w in row) for row in g]

    @lru_cache(None)
    def visit(mask):
        if mask == 0:
            return 0
        v = mask.bit_length() - 1
        m = mask ^ (1 << v)
        return max(visit(m), 1 + visit(m & ~rows[v]))

    result = visit((1 << len(g)) - 1)
    visit.cache_clear()
    return result


def too_large(g, remaining, k):
    # Independent cross-check using ordered lists and ordinary sets.
    if k == 0:
        return True
    while len(remaining) >= k:
        u = min(remaining)
        remaining.remove(u)
        if too_large(g, remaining - g[u], k - 1):
            return True
    return False


def certify(g, cap, cyclic=False):
    triangles(g)
    check(alpha(g) == cap)
    if cyclic:
        check(all(g[i] == {(j+i) % len(g) for j in g[0]} for i in range(len(g))))
        check(not too_large(g, set(range(1, len(g))) - g[0], cap))
    else:
        check(not too_large(g, set(range(len(g))), cap+1))


def exposed(g, edges, anchors):
    vs = [v for e in edges for v in e] + list(anchors)
    check(len(set(vs)) == len(vs))
    check({tuple(sorted(e)) for e in edges} ==
          {tuple(sorted((u, v))) for u, v in combinations(vs, 2) if v in g[u]})


def prepare(g, c, d, z, w, t):
    # Strip cd and build the t auxiliary edges. Retain explicit expansion rows.
    check(d in g[c] and t >= 1)
    old = [x for x in range(len(g)) if x not in (c, d)]
    index = {x: i for i, x in enumerate(old)}
    out = [{index[y] for y in g[x] if y in index} for x in old]
    L, D = ({index[y] for y in g[x] if y in index} for x in (c, d))
    check(z != w and {index[z], index[w]} <= L | D)
    R, S = (out[index[x]] - L - D for x in (z, w))
    check(R.isdisjoint(S))
    pairs = []
    for _ in range(t):
        r = add(out, R)
        s = add(out, S | {r})
        pairs.append((r, s))
    rows = [(L | {p[int(i == j)] for j, p in enumerate(pairs, 1)},
             D | {p[int(i != j)] for j, p in enumerate(pairs, 1)})
            for i in range(t+1)]
    return out, index, rows, R, S


def expand(g, c, d, z, w, t):
    out, index, rows, _, _ = prepare(g, c, d, z, w, t)
    edges = []
    for A, B in rows:
        u = add(out, A)
        edges.append((u, add(out, B | {u})))
    return out, index, edges


def controls():
    h = circ(63, (1, 3, 9, 15, 20, 22))
    certify(h, 13, True)
    g = circ(35, (8, 12, 14, 17))
    certify(g, 8, True)
    e = [(0, 14), (34, 20), (4, 25), (5, 19), (9, 30), (24, 10), (29, 15)]
    exposed(g, e, [])
    p, index, f = expand(g, 0, 14, 8, 22, 3)
    f += [(index[x], index[y]) for x, y in e[1:]]
    check(len(p) == 47 and len(f) == 10)
    exposed(p, f, [])
    certify(p, 11)
    print("two checks each: (63,13), (35,8), (47,11), induced edges 7 -> 10")
    for b in range(13, 16):
        m, n = b-9, 63+4*(b-13)
        t = m // 2
        margin = (n+1-3*b)*m + 2*t*(b-1) - t*(t+1) - (b-1)*(b-2)
        check(margin > 0)
        print("exposure", b, "margin", margin)


six = [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 3), (4, 5)]
cross = [(0, 3), (1, 2), (2, 0), (3, 1)]


def sites(g, rows):
    i = len(g)
    for row in rows:
        add(g, row)
    for x, y in six:
        join(g, i+x, i+y)
    return i


def couple(g, starts):
    for i, j in combinations(starts, 2):
        for x, y in cross:
            join(g, i+x, j+y)


def example(t, k):
    # On the left use an actual expansion. On the right start at rank 3.
    base = circ(8, (1, 4))
    left, ix, edges = expand(base, 0, 1, 4, 5, t)
    xx = [ix[v] for v in (3, 6)[:k]]
    exposed(left, edges, xx)
    check(alpha(left) == t+3)
    off = len(left) - 2*len(edges)
    g = [{x for x in row if x < off} for row in left[:off]]
    right, iy, rows, R, S = prepare(base, 0, 1, 4, 5, t)

    def shift(row):
        return {v+off for v in row}

    g += [shift(row) for row in right]
    Y = (3, 6) if k == 2 else (6,) if k == 1 else ()
    yy = [iy[v] for v in Y]
    xr = {x for x, y in zip(xx, yy) if y in R}
    xs = {x for x, y in zip(xx, yy) if y in S}
    for x, y in zip(xx, yy):
        row = g[x] | g[y+off]
        check(any(v >= off+6 for v in row))
        join(g, x, y+off)
        add(g, row)
    starts = []
    for (a, b), (l, d) in zip(edges, rows):
        A, B = left[a] - {b}, left[b] - {a}
        L, D = shift(l), shift(d)
        starts.append(sites(g, [A | shift(R), B | shift(S), xs | L, xr | D, A | L, B | D]))
    couple(g, starts)
    check(len(g) == len(left)+len(base)+k+6*t+2)
    triangles(g)
    result = alpha(g)
    check(result <= 6+2*t)
    print("coupled", t, k, "order", len(g), "alpha", result)


def simultaneous():
    # Two octagons with antipodal chords on the right. Join the exteriors
    # through one new anchor. On the left take two disjoint edges and an isolate.
    base = circ(8, (1, 4))
    right = base + [{v+8 for v in row} for row in base]
    anchor = add(right, {3, 11})
    triangles(right)
    check(alpha(right) == 7)
    left = [{1}, {0}, {3}, {2}, set()]
    exposed(left, [(0, 1), (2, 3)], [4])
    ends = {0, 1, 8, 9}
    old = [v for v in range(len(right)) if v not in ends]
    ix = {v: i for i, v in enumerate(old)}
    g = [{ix[w] for w in right[v] if w in ix} for v in old]
    x = add(g, set())
    y = ix[anchor]
    row = g[y].copy()
    join(g, x, y)
    add(g, row)
    starts = []
    for a in (0, 8):
        c, d, z, w = a, a+1, a+4, a+5
        check(d in right[c] and z in right[c] and w in right[d] and w in right[z])
        check(not ({c, d, z, w} & right[anchor]))
        L, D = [{ix[v] for v in right[h] if v in ix} for h in (c, d)]
        R, S = [g[ix[h]] - L - D for h in (z, w)]
        check(not R & S)
        starts.append(sites(g, [R, S, L, D, L, D]))
    triples = {i+j for i in starts for j in (0, 3, 4)}
    check(all(not g[u] & triples for u in triples))
    check(len(g) == len(left)+len(right)+5)
    certify(g, 10)
    print("simultaneous triples, order", len(g), "alpha 10")


def shore_table():
    from pathlib import Path

    lines = Path(__file__).with_name("Shore.md").read_text().splitlines()
    table = [[int(t) for t in line.split("|")[1:-1]]
             for line in lines if line.startswith("| ") and line[2].isdigit()]
    result = []
    limits = [[17, 12, 11, 9], [8, 6, 4], [3, 2], [0]]
    for h, row in enumerate(limits, 8):
        for b, l in enumerate(row):
            K = 13*h-108+2*l
            error = []
            for j in range(2, 7):
                bound = max([0]+[min(2*(r*r//4)-4*r+6, K+13-5*j-3*r)
                                 for r in range(7, 12)])
                error.append((j-1)*bound)
            check(error.pop() == 0)
            contact = 16 if b == 3 else 2*l
            final = 6+27*h+3*h*b+3*contact-h*(10-h)+max(error)
            result.append([h, b, l, K, *error, final])
    check(result == table and max(r[-1] for r in result) == 326)
    print("shore table verified, maximum 326")


def site_checks():
    g = []
    starts = [sites(g, [set()]*6) for _ in range(3)]
    couple(g, starts)
    triangles(g)
    hist = Counter()
    for mask in range(1 << 12):
        selected = {i for i in range(12) if mask >> i & 1}
        if any(g[i] & selected for i in selected):
            continue
        hist[len(selected)] += 1
        check(len(selected) <= 5)
        for j in (0, 6):
            part = {i-j for i in selected if j <= i < j+6}
            check(len(part) <= 3)
            if len(part) == 3:
                check(part in ({0, 3, 4}, {1, 2, 5}))
            if len(part) >= 2:
                check(part & {0, 1, 4, 5} and part & {2, 3, 4, 5})
    print("two copies", [hist[i] for i in range(6)])
    # For each auxiliary selection take all compatible endpoints.
    for t in range(1, 10):
        for z in product((-1, 0, 1), repeat=t):
            s = t - z.count(-1)
            choices = [{u for u in (0, 1) if all(v < 0 or v != (u ^ int(i == j))
                        for j, v in enumerate(z, 1))} for i in range(t+1)]
            m = sum(map(bool, choices))
            check(s+m <= t+2)
            if s+m == t+2:
                check(s and all({u} in choices for u in (0, 1)))
    print("auxiliary choices t=1..9 OK")


if __name__ == "__main__":
    controls()
    site_checks()
    shore_table()
    simultaneous()
    for params in [(1, 0), (1, 1), (1, 2), (2, 1), (3, 0)]:
        example(*params)
