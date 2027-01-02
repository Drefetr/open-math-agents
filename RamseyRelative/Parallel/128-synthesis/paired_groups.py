"""Check paired group wiring on sparse physical blocks."""
from fractions import Fraction
from itertools import combinations, permutations, product
from shared_relay_loss import edge, forbidden, induced, safe, subsets


def template():
    q = {}
    for i in range(8):
        edge(q, i, (i+1) % 8)
        edge(q, i, (i+4) % 8)
    assert all(len(e) == 2 for e in forbidden(q))
    assert max(len(S) for S in subsets(q) if safe(forbidden(q), S)) == 3
    # Extract smaller matched templates from the same host.
    for r in range(1, 5):
        pairs = [(i, i+4) for i in range(r)]
        h = induced(q, set(q)-{x for pair in pairs for x in pair})
        assert all(y in h[x] for x, y in pairs)
    return q


def physical(q, m):
    g = {}
    A, P, Y = set(range(4)), set(), set()
    rows, ends, groups = {}, {}, {}
    ids = iter(range(4, 1000))
    for i in A:
        group = set()
        for _ in range(m):
            p, x, u, v, y, w = [next(ids) for _ in range(6)]
            group.add(p)
            groups[p] = i
            ends[p] = [x, y]
            rows[p] = [{x, v}, {u, y}]
            for t in (p, w):
                for z in (x, u, v, y):
                    edge(g, t, z)
            for a, b in [(x, u), (u, v), (v, y), (i, p), (i, x), (i, y)]:
                edge(g, a, b)
        P.update(group)
        for _ in range(m+2):
            z = next(ids)
            Y.add(z)
            for t in group | (A-{i}):
                edge(g, z, t)
    old = forbidden(g)
    h = induced(g, A | P | Y)
    sites = {}
    for p in P:
        sites[p] = [next(ids), next(ids)]
        edge(h, *sites[p])
        for bit, s in enumerate(sites[p]):
            for x in rows[p][bit]:
                edge(h, x, s)
    assert len(g)-len(h) == 3*len(A)
    # A private block for each simultaneous choice.
    reps = [min(p for p in P if groups[p] == i) for i in range(4)]
    assert safe(forbidden(h), {s for p in reps for s in [sites[p][1], ends[p][0]]})
    images = {s: groups[p]+4*(bit ^ (p % 2))
              for p in P for bit, s in enumerate(sites[p])}
    for s, t in combinations(images, 2):
        if images[s] % 4 != images[t] % 4 and images[t] in q[images[s]]:
            edge(h, s, t)
    F = forbidden(h)
    assert all(len(e) == 2 for e in F if e & images.keys())
    for p in P:
        for bit, site in enumerate(sites[p]):
            assert not safe(old, {p, groups[p], ends[p][1-bit]})
            for e in old:
                if p in e and not e & (A | Y):
                    assert not safe(F, (e-{p}) | {site})
    best = 0
    for choices in product([-1, 0, 1], repeat=len(reps)):
        J = {p: b for p, b in zip(reps, choices) if b >= 0}
        S = {sites[p][b] for p, b in J.items()}
        if not safe(F, S):
            continue
        T = {ends[p][1-b] for p, b in J.items()}
        assert safe(F, S | T)
        B = {i for i in A if safe(old, T | set(J) | {i})}
        assert B == A-{groups[p] for p in J}
        assert safe(old, T | set(J) | B)
        best = max(best, len(A-B))
    assert best == 3


def collisions(q):
    # Each index names one pivot. Repeated indices in Gp share a group.
    Gp = [0, 0, 1, 2, 3]
    loads = [[0, 1, 2], [0, 2, 3, 4], [1, 2], [3, 4]]
    pi = Fraction(sum(map(len, q.values()))//2-4, 24)
    bound = sum(min(1, pi*sum(Gp[i] != Gp[j] for i, j in combinations(L, 2)))
                for L in loads)
    costs = []
    for perm in permutations(range(4)):
        for bits in product(range(2), repeat=len(Gp)):
            images = [perm[g]+4*b for g, b in zip(Gp, bits)]
            rows = [set() for i in images]
            for x, L in enumerate(loads):
                for i in L:
                    rows[i].add(x)
            conflicts = [(i, j) for i, j in combinations(range(len(Gp)), 2)
                         if Gp[i] != Gp[j] and images[i] in q[images[j]]]
            delete = set().union(*(rows[i] & rows[j] for i, j in conflicts))
            assert all(not (rows[i] & rows[j])-delete for i, j in conflicts)
            costs.append(len(delete))
    assert Fraction(sum(costs), len(costs)) <= bound


if __name__ == "__main__":
    Q = template()
    physical(Q, 1)
    physical(Q, 3)
    collisions(Q)
    print("Paired groups: matched restrictions, projections, blocker patterns and union cost passed.")
