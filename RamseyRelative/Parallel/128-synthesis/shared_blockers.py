"""Check live projections and the centre-sharing family. No order search."""
from itertools import product, combinations
from shared_relay_loss import edge, forbidden, induced, safe, subsets


def matching(incidences):
    pairs = {}
    def extend(a, seen):
        for x in incidences[a] - seen:
            seen.add(x)
            if x not in pairs or extend(pairs[x], seen):
                pairs[x] = a
                return True
        return False
    return sum(extend(a, set()) for a in incidences)


def records(G, A, H):
    original = forbidden(G)
    return [(a, e-{a}) for a in A for e in original
            if a in e and e-{a} <= H.keys() and safe(forbidden(H), e-{a})]


def exchanges():
    G = {}
    A = {0, 1, 2}
    # Repeated pair, two competing pairs, bare singleton, lost tip.
    for a, x, y in [(0, 3, 4), (1, 3, 4), (1, 4, 5),
                    (2, 5, 6), (2, 7, 8)]:
        for u, v in [(a, x), (a, y), (x, y)]:
            edge(G, u, v)
    for x in (3, 4, 5):
        edge(G, x, x+6)
        edge(G, x+1, x+6)
    edge(G, 2, 3)
    H = induced(G, A)
    old, new = forbidden(G), forbidden(H)
    R = records(G, A, H)
    assert len(R) == 5 and all(7 not in e for a, e in R)
    varying = False
    for T in subsets(H):
        if not safe(new, T):
            continue
        live = [(a, e) for a, e in R if e <= T]
        values = set()
        for choice in product(*(e for a, e in live)):
            D = {a: set() for a in A}
            for (a, _), x in zip(live, choice):
                D[a].add(x)
            values.add(matching(D))
        varying |= len(values) > 1
        optimum = min(len(A-B)+len(T-U) for B in subsets(A)
                      for U in subsets(T) if safe(old, B | U))
        assert min(values) == optimum
    assert varying


def family(q, g, m):
    G = {}
    groups = [set(range(i*g, (i+1)*g)) for i in range(q)]
    A = set.union(*groups)
    classes = []
    leaves = set()
    for i in range(q):
        z = q*g+i*(m+2)
        V = set(range(z+2, z+2+m))
        classes.append(V)
        leaves.add(z+1)
        edge(G, z, z+1)
        for x in V:
            for a in A:
                edge(G, a, x)
            edge(G, z, x)
        for a in A-groups[i]:
            edge(G, z, a)
    H = induced(G, A)
    all_points = set.union(*classes)
    old, base = forbidden(G), forbidden(H)
    assert safe(old, all_points | leaves) and safe(base, all_points | leaves)
    assert all(G[a] & G[b] >= all_points for a, b in combinations(A, 2))
    D = {a: set() for a in A}
    for a, e in records(G, A, H):
        assert len(e) == 1
        D[a].update(e)
    assert all(D[a] == classes[a//g] for a in A)
    # Blow up an odd cycle. Its independence number is floor(q/2).
    for i, V in enumerate(classes):
        for x in V:
            for y in classes[(i+1) % q]:
                edge(H, x, y)
    F = forbidden(H)
    assert all(len(e) == 2 for e in F)
    losses = []
    for I in subsets(range(q)):
        T = {x for i in I for x in classes[i]}
        if safe(F, T):
            loss = matching({a: D[a] & T for a in A})
            assert loss == len(I)*g
            losses.append(loss)
    assert max(losses) == (q//2)*g


if __name__ == "__main__":
    exchanges()
    family(5, 2, 3)
    family(7, 3, 5)
    print("Shared blockers: live records, optimal exchange and group losses passed.")
