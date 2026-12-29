"""Ambient validator adapted from 09-search/host.py (7bca6a1eb3).

The terminal restriction is made only after marking all ambient edges.
"""
from itertools import combinations


def require(test, reason):
    if not test:
        raise ValueError(reason)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def pack(labels):
    mask = 0
    for i in labels:
        mask |= 1 << i
    return mask


def adjacency(n, edges):
    graph = [0] * n
    for i, j in edges:
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    return tuple(graph)


def free(g, points):
    return all(not (g[i] & points) for i in bits(points))


def safe_sets(g, triangles, remaining, need):
    if len(g) == 920 and need >= 218:
        from grouped import safe_sets as grouped_sets
        yield from grouped_sets(g, triangles, remaining, need, plain_safe_sets)
    else:
        yield from plain_safe_sets(g, triangles, remaining, need)


def plain_safe_sets(g, triangles, remaining, need):
    """Yield every safe set of size need. g contains bare edges.

    Binary conflicts are updated on including the first point of a triangle.
    A matching bounds the number of additional points that can still fit.
    """
    through = [[] for _ in g]
    for a, b, c in triangles:
        through[a].append((b, c))
        through[b].append((a, c))
        through[c].append((a, b))

    def search(pool, k, conflict):
        if k == 0:
            yield 0
            return
        if pool.bit_count() < k:
            return
        left, bound = pool, pool.bit_count()
        while left:
            x = left & -left
            left ^= x
            mates = conflict[x.bit_length()-1] & left
            if mates:
                left ^= mates & -mates
                bound -= 1
                if bound < k:
                    return
        v = max(bits(pool), key=lambda i: ((conflict[i] & pool).bit_count(),
                                          len(through[i])))
        rest = pool ^ (1 << v)
        child = conflict
        if through[v]:
            child = list(conflict)
            for i, j in through[v]:
                child[i] |= 1 << j
                child[j] |= 1 << i
        for hit in search(rest & ~conflict[v], k-1, child):
            yield hit | (1 << v)
        yield from search(rest, k, conflict)

    if need >= 0:
        yield from search(remaining, need, g)


def safe_witness(g, triangles, remaining, need):
    return next(safe_sets(g, triangles, remaining, need), None)


def read_host(data):
    require(type(data) is dict and set(data) == {
        'n', 'cap', 'root', 'terminal', 'edges', 'sign'}, 'host schema')
    require(all(type(data[k]) is list for k in ('terminal', 'edges', 'sign')), 'lists')
    n, C, root = data['n'], data['cap'], data['root']
    require(type(n) is int and n >= 6 and type(C) is int and C >= 4, 'n or cap')

    def label(i):
        require(type(i) is int and 0 <= i < n, 'label')
        return i

    def edge(i, j):
        require(label(i) != label(j), 'loop')
        return min(i, j), max(i, j)

    terminal = {label(i) for i in data['terminal']}
    require(label(root) in terminal and len(terminal) == len(data['terminal']), 'terminal')
    E = {edge(i, j) for i, j in data['edges']}
    require(len(E) == len(data['edges']), 'duplicate edge')
    G = adjacency(n, E)
    bare, triangles = set(), []
    for i, j in sorted(E):
        common = G[i] & G[j]
        if not common:
            bare.add((i, j))
        else:
            require(free(G, common), 'K4')
            triangles.extend((i, j, k) for k in bits(common) if k > j)

    sign = {}
    for i, j, s in data['sign']:
        e = edge(i, j)
        require(e not in sign and type(s) is int and s in (0, 1), 'sign')
        sign[e] = s
    marked = {e for e in E - bare if set(e) <= terminal}
    require(sign.keys() == marked, 'sign precisely the ambient marked edges in F')
    for tri in triangles:
        if set(tri) <= terminal:
            require(len({sign[e] for e in combinations(tri, 2)}) == 2, 'unsplit triangle')

    F = pack(terminal)
    B = adjacency(n, bare)
    spokes = G[root] & F
    require(spokes.bit_count() == 5 and (B[root] & F).bit_count() == 1,
            'one bare and four marked terminal spokes')
    link = spokes & ~B[root]
    for i in bits(link):
        require((G[i] & link).bit_count() == 2 and
                {sign[edge(i, j)] for j in bits(G[i] & link)} == {0, 1},
                'alternating link')
    first = link & ~G[next(bits(link))]
    shores = [tuple(bits(first)), tuple(bits(link ^ first))]
    P = F & ~(spokes | (1 << root))
    bad = safe_witness(B, triangles, (1 << n)-1, C+1)
    if bad is not None:
        raise ValueError(f'ambient safe set exceeds cap: {list(bits(bad))}')
    sides = []
    for s in range(2):
        H = adjacency(n, [e for e in bare if set(e) <= terminal] +
                      [e for e in sign if sign[e] == s])
        require(all(free(H, H[i]) for i in terminal), 'side triangle')
        J = tuple(N & P if (1 << i) & P else 0 for i, N in enumerate(H))
        require(safe_witness(J, [], P, C) is None, 'exterior rank')
        rows = [tuple(H[i] & P for i in shore) for shore in shores]
        for a, z in rows:
            for row in (a, z):
                require(safe_witness(J, [], P & ~row, C-1) is None, 'old top')
            require(safe_witness(J, [], P & ~(a | z), C-2) is None, 'old near')
        sides.append((J, rows, H))
    return dict(n=n, cap=C, N=len(terminal), F=F, P=P, shores=shores,
                p=next(bits(B[root] & F)), bare=len(bare), marked=len(E-bare),
                triangles=len(triangles), sides=sides,
                external=sum(not G[u] & G[v] & F for u, v in marked))
