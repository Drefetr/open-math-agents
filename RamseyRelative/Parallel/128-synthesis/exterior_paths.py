"""Local checks for ExteriorPaths. All clique tests use actual tips."""
from itertools import product
from shared_relay_loss import bare_rank, edge, forbidden, induced, safe, subsets


def join(g, left, right):
    for v in left:
        for w in right:
            edge(g, v, w)


def subdivision(arcs):
    base, g = {}, {}
    X = set()
    for j, (tail, head) in enumerate(arcs):
        edge(base, tail, head)
        x, u = 100+j, 200+j
        X.add(x)
        edge(g, tail, x)
        edge(g, x, u)
        edge(g, u, head)
    q = bare_rank(base)
    b = len(set(base)-{h for _, h in arcs})
    c = len(arcs)+q
    assert q >= 2 and b <= 1 and bare_rank(g) == c
    assert bare_rank(induced(g, set(base))) == c-q
    assert bare_rank(induced(g, X)) == c-q+b
    left, right = range(300, 300+q), range(400, 400+q-b)
    join(g, left, base)
    join(g, right, X)
    join(g, left, right)
    assert bare_rank(g) == c and 2*q-b >= q+q//2


def units():
    # A singleton and a subdivided K2
    g = {0: set()}
    for i in range(1, 4):
        edge(g, i, i+1)
    assert bare_rank(g) == 3
    join(g, [5, 7], [0])
    join(g, [6, 7], [1, 4])
    edge(g, 5, 6)
    assert bare_rank(g) == 3


def exit_cut(F, T, J, pairs, starts):
    # All X blockers used in these examples are singletons.
    U = set(pairs.values())
    ends = T-J-U
    arcs = {}
    inverse = {u: x for x, u in pairs.items()}
    for x in pairs:
        blocks = [e-{x} for e in F if x in e and e-{x} <= T-J]
        assert all(len(B) == 1 for B in blocks)
        arcs[x] = {inverse.get(z, z) for B in blocks for z in B}

    def reach(cut):
        seen = starts-cut
        while True:
            more = {z for x in seen for z in arcs.get(x, ())}-cut-seen
            if not more:
                return seen
            seen |= more

    return reach(set()), next(len(S) for S in subsets(set(pairs)|ends)
                              if not reach(S) & ends)


def chain(m):
    g = {}
    z, i = 2*m, 2*m+1
    for v in range(z+1):
        edge(g, v, (v+1) % (z+1))
    edge(g, i, 0)
    pairs = {x: x-1 for x in range(1, z, 2)}
    T = set(g)-set(pairs)-{0}
    assert bare_rank(g) == m+1 == len(T)
    assert bare_rank(induced(g, {i})) == m
    assert safe(forbidden(g), T)
    assert exit_cut(forbidden(g), T, {i}, pairs, {1}) == (set(pairs)|{z}, 1)


def marked():
    # Two row edges with a shared request and distinct exterior tips.
    g = {}
    row = [{0, 1}, {2, 3}]
    A, I, pairs = {4}, set(range(4)), {7: 5, 8: 6}
    for (x, u), B in zip(pairs.items(), row):
        edge(g, *B)
        join(g, A|{u}, B)
        join(g, [x], [u, x+2])
    edge(g, 5, 6)
    F, T = forbidden(g), I|{9, 10}
    tops = [S for S in subsets(g) if safe(F, S)]
    assert T in tops and max(map(len, tops)) == len(T)
    assert all(safe(F, S|A) for S in tops if not any(B <= S for B in row))
    for J in map(set, product(*row)):
        for B, u in zip(row, pairs.values()):
            assert B|{u} in F and J & B <= g[u] and u not in T
        assert exit_cut(F, T, J, pairs, set(pairs))[1] == 2


def reuse():
    # A C4 row, with a common tip and an optional private tip per edge.
    row = [{i, (i+1) % 4} for i in range(4)]
    for extra in (False, True):
        g = {}
        for j, B in enumerate(row):
            edge(g, *B)
            join(g, [4, 5+j] if extra else [4], B)
        F = forbidden(g)
        lists = [{u for u in set(g)-set(range(4)) if B|{u} in F} for B in row]
        defect = max(min(len(J) for J in subsets(range(4))
                         if all(J & row[j] for j in R))
                     - len(set().union(*(lists[j] for j in R)))
                     for R in subsets(range(4)))
        assert defect == int(not extra)
        for proj in product(*row):
            assert any(len({proj[j] for j in S}) == len(S) == 2-defect
                       and any(len(set(vals)) == len(S)
                               for vals in product(*(lists[j] for j in S)))
                       for S in subsets(range(4)))


if __name__ == "__main__":
    subdivision([(i, (i+1) % 5) for i in range(5)])
    subdivision([(0, 1), (0, 2), (2, 3), (2, 4)])
    units()
    for n in (2, 5, 15):
        chain(n)
    marked()
    reuse()
    print("Exterior paths, two-row gains, marked projections and shared tips passed.")
