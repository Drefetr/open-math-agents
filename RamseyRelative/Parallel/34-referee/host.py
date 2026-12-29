"""Finite Debt control. The sender-free seeds do not force a live deletion."""
from itertools import combinations, product
from debt import bits, edges, pentagons, require, union


def control(r, menus, link, assignments):
    # Unsigned bare edges, signed marked edges, and spokes erased before
    # signing. Integer labels make common-neighbour checks inexpensive.
    g, marked, colours = [], [], [[], []]

    def point():
        for seq in [g, marked, *colours]:
            seq.append(0)
        return len(g)-1

    def add(u, v, s=-1):
        require(u != v and not g[u] >> v & 1)
        for seq in [g] + ([marked] if s >= 0 else []) + ([colours[s]] if s in (0, 1) else []):
            seq[u] |= 1 << v
            seq[v] |= 1 << u

    def mask(labels):
        return sum(1 << x for x in set(labels))

    def free(seq, labels):
        chosen = mask(labels)
        return all(not seq[x] & chosen for x in labels)

    ids, two = range(r), range(2)
    o = [point() for i in ids]
    p = [point() for i in ids]
    a = {(s, i, b): point() for s, i, b in product(two, ids, two)}
    boundary = set(o+p+list(a.values()))
    for i in ids:
        add(o[i], p[i])
        for s, b in product(two, repeat=2):
            add(o[i], a[s, i, b], s)
            add(a[0, i, s], a[1, i, b], 1 ^ s ^ b)

    cores, planted, guard = {}, {}, {}
    for A, i in product(two, ids):
        h = {(s, b, j): point() for s, b, j in product(two, two, range(4))}
        gs = set()
        for (s, b, j), x in h.items():
            for l in ids:
                add(x, a[A, l, b], s)
            if j < 2:
                add(x, a[1-A, i, j], b ^ j)
                if b == 0:
                    add(x, h[s, 1, j], 1-s)
            if s == 0:
                add(x, h[1, 1-b, 1-j if j < 2 else j])
                for k in range(4):
                    if max(j, k) < 2:
                        continue
                    y = guard[A, i, b, j, k] = point()
                    gs.add(y)
                    for l in ids:
                        add(y, a[A, l, 1-b])
                    add(y, x, 1)
                    add(y, h[1, b, k], 0)
                    add(x, h[1, b, k], 0)
        cores[A, i] = gs | set(h.values())
        for s in two:
            planted[A, i, s] = gs | {x for (z, _, _), x in h.items() if z == s}

    first = len(g)
    for i, j in combinations(ids, 2):
        for b, d in product(two, repeat=2):
            v = point()
            add(v, a[0, i, b])
            add(v, a[0, j, d])
    e = {(i, b): point() for i, b in product(ids, two)}
    markers = set(e.values())
    q, f = point(), point()
    for i in ids:
        add(q, a[0, i, 0])
        for b in two:
            add(e[i, b], a[0, i, b])
    t = len(menus)
    deleted, rims = [], []
    for j in range(r+t):
        # Use only the 40-vertex part of 19 before either sender round.
        y = point()
        deleted.append(y)
        h = [point() for _ in range(9)]
        rims.append(h)
        for x in h:
            add(y, x, 2)
        for u, v, s in link:
            add(h[u], h[v], s)
            z = point()
            for x in (h[u], h[v]):
                add(x, z, 1-s)
                w = point()
                add(w, z, s)
                add(w, x, s)
    H0 = {point() for _ in range(400)}
    aux = set(range(first, len(g)))
    c = 75*r+len(aux)
    C = c+r
    private, neutral, pair = {}, [set(), set()], {}
    for A in two:
        for target in sorted(aux | set.union(*(cores[1-A, i] for i in ids))):
            x = private[A, target] = point()
            neutral[A].add(x)
            if target not in deleted[:t]:
                add(x, target)
            for i in ids:
                b = int(bool(g[target] >> a[A, i, 0] & 1))
                require(not g[target] >> a[A, i, b] & 1)
                add(x, a[A, i, b])
        for j, b in product(ids, two):
            x = pair[A, j, b] = point()
            neutral[A].add(x)
            for i in ids:
                add(x, a[A, i, b if j == i else 0])
    M = [{point(), point()} for _ in ids]
    for label in M:
        for A, x in enumerate(sorted(label)):
            neutral[A].add(x)
            for i in ids:
                add(x, a[A, i, 0])
    excluded = {(private[0, x], private[1, x]) for x in aux}
    excluded |= {(pair[0, i, b], pair[1, i, b]) for i, b in product(ids, two)}
    excluded |= set(product(map(min, M), map(max, M)))
    for x, y in product(*neutral):
        if (x, y) not in excluded:
            add(x, y)
    for i in ids:
        add(p[i], private[0, q])
    for j, x in enumerate(deleted):
        for u in H0:
            add(x, u)
        if j < t:
            for u in markers | {f} | set().union(*(M[k] for k in bits(menus[j]))):
                add(x, u)

    P = set(range(len(g))) - boundary - set(deleted)
    dead = mask(deleted)
    triangles = 0
    for x, row in enumerate(g):
        for y in bits(row):
            if x >= y:
                continue
            common = row & g[y]
            require(bool(common) == bool(marked[x] >> y & 1))
            for z in bits(common):
                if y < z:
                    triangles += 1
                    require(not g[z] & common)
                    if not {x, y, z}.intersection(deleted):
                        require(all(col[x] & mask([y, z]) or col[y] >> z & 1 for col in colours))
    bare = [x & ~m for x, m in zip(g, marked)]
    require(all(not (marked[x] & ~dead & ~(colours[0][x] | colours[1][x]))
                for x in P | boundary))
    require(all(marked[x].bit_count() == 9 and bare[x].bit_count() ==
                400 + (2*r+1+2*menus[j].bit_count() if j < t else 2)
                for j, x in enumerate(deleted)))
    print('sender-free blocks, menus, order, C, triangles', r, menus, len(g), C, triangles)

    for s in two:
        H = [(x | y) & ~dead for x, y in zip(bare, colours[s])]
        for x in deleted:
            H[x] = 0
        for x in P | boundary:
            require(all(not H[x] & H[y] for y in bits(H[x])))
        for A in two:
            top = neutral[A].union(*(planted[A, i, s] for i in ids))
            require(len(top) == c and free(H, top | set(o)))
            if A == 0:
                top = (top - {private[0, q]}) | {q}
            else:
                FB = top
            for i in ids:
                require(not mask(top) & ~(H[a[A, i, 0]] | H[a[A, i, 1]]))
                for tuples in product(*[(o[j], p[j]) for j in ids if j != i]):
                    require(free(H, top | set(tuples)))
        # Test each removable clause and all bare restorations on this side.
        extra = [set(bits(bare[x])) for x in deleted]
        require(all(row <= P and free(H, row) for row in extra))
        for j in range(t):
            for (u, v, col), word in zip(link, assignments):
                if col != s:
                    continue
                chosen = extra[j] | {x for k, x in enumerate(rims[j]) if word[k] == s}
                induced = {frozenset((x, y)) for x in chosen for y in bits(H[x]) if y in chosen}
                require(induced == {frozenset((rims[j][u], rims[j][v]))})

        # Empty block graph, and a directed complete graph. Inspect every
        # possible cross pair on the planted site types, beyond the ones used.
        for arcs in ([], [(j, i) for i, j in combinations(ids, 2)]):
            lists = [1 << i for i in ids]
            rows = []
            for i in ids:
                x, z = [set(bits(H[a[0, i, b]])) & P for b in two]
                y = {f} | {v for (k, _), v in e.items() if k != i}
                u = (x & cores[1, i]) | {guard[0, i, 1, 2, 0], f} | markers | M[i]
                w = ((z & cores[1, i]) | {guard[0, i, 1, 2, 1], f} | markers | M[i])
                w -= {e[k, 1] for j, k in arcs if j == i}
                T = {guard[A, i, 0, 2, k] for A, k in product(two, (2, 3))}
                rows += [x, y, z, u, set(), w, T]
            require(all(free(H, row) for row in rows))
            require(all(not row & set().union(*rims) for row in rows))
            for k, l in edges(r, (1 << r)-1, tuple(range(1, r))+(0,), arcs):
                require(not rows[k] & rows[l])
            types = [7*i+j for i in ids for j in (0, 1, 2, 3, 5)]
            possible = {frozenset((u, v)) for u, v in combinations(types, 2)
                        if u//7 != v//7 and not rows[u] & rows[v]}
            require(possible == {frozenset((7*i+5, 7*j+2)) for i, j in arcs})
            require(all(row & rows[k] for row in extra[:t] for k in types))
            require(all(x & y for x, y in combinations(extra[:t], 2)))
            losses = []
            for A, X in product(range(1 << r), range(1 << t)):
                if any(A >> i & A >> j & 1 for i, j in arcs):
                    continue
                drop = union(lists, A) | union(menus, X)
                take = FB - {max(M[i]) for i in bits(drop)}
                sites = set()
                for i in ids:
                    if A >> i & 1:
                        for k in (7*i, 7*i+2):
                            points = rows[k] & planted[1, i, s]
                            require(len(points) == 1)
                            take -= points
                        sites.update(7*i+k for k in (0, 2, 3, 5))
                    else:
                        sites.add(7*i+1)
                require(free(H, take))
                require(all(not rows[k] & take for k in sites))
                require(all(not extra[j] & take for j in bits(X)))
                require(all(not e0 <= sites for e0 in possible))
                excess = len(take)+len(sites)+X.bit_count()-C
                require(excess == A.bit_count()+X.bit_count()-drop.bit_count())
                losses.append(excess)
            print('side, arcs, lower witnesses, greatest excess', s, arcs, len(losses), max(losses))


if __name__ == '__main__':
    link, words = pentagons()
    control(2, [1], link, words)
    control(2, [3], link, words)
    control(3, [1, 2], link, words)
