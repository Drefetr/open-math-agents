"""Trace formula against actual conflicts in the rebuilt graph."""
from itertools import combinations, product
from random import Random

from contact_tables import add, edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from marked_vertex_returns import safe


def test(g, P, X, C, a):
    W = set(g)-P-X
    stats = [0, 0]
    valid = True
    for T in subs(W):
        if any(all(y in g[x] for x, y in combinations(e, 2))
               for e in combinations(T, 3)):
            continue
        if any(y in g[x] and not g[x] & g[y] for x, y in combinations(T, 2)):
            continue
        def allowed(u):
            R = T & g[u]
            return all(not g[y] & R and g[y] & g[u] for y in R)
        A = {x for x in X if allowed(x)}
        I = {i for i in P if allowed(i)}
        d = C-a-len(T)-len(A)
        counts = []
        for i in I:
            active = 0
            for x in g[i] & A:
                tips = g[x] & g[i]
                live = not tips or bool(T & tips)
                active += live
                if tips:
                    stats[int(live)] += 1
            counts.append(active)
        valid &= len(T)+len(A) <= C
        valid &= counts.count(0) <= d if d >= 0 else all(c >= 1-d for c in counts)
    return valid, stats


def traces():
    rng = Random(151)
    P, X = {0, 1}, {2, 3, 4}
    forced = inactive = good = bad = rejected = 0
    for _ in range(55):
        H = graph(8, [])
        for x, y in combinations(H, 2):
            common = H[x] & H[y]
            if y >= 5 and rng.random() < .53 and not any(H[z] & common for z in common):
                edge(H, x, y)
        for assignment in product([-1, 0, 1], repeat=3):
            g = {x: set(H[x]) for x in H}
            for x, i in enumerate(assignment, 2):
                if i >= 0:
                    edge(g, x, i)
            if any(g[z] & g[i] & g[x] for i in P for x in X & g[i] for z in g[x] & g[i]):
                rejected += 1
                assert any(all(y in g[x] for x, y in combinations(Q, 2))
                           for Q in combinations(g, 4))
                continue
            F = conflicts(g)
            old = [T for T in subs(g) if safe(F, T)]
            C = max(map(len, old))+rng.randrange(2)
            a = rng.choice([1, 2])
            actual = all(len(T) <= C-a for T in old if T & P)
            verdict, (lo, hi) = test(g, P, X, C, a)
            assert verdict == actual
            inactive += lo
            forced += hi
            good += verdict
            bad += not verdict
    assert min(good, bad, inactive, forced, rejected)
    return good, bad, inactive, forced, rejected


def essential():
    p, a = 3, 2
    P = set(range(p))
    def host(reset):
        g = graph(p, [])
        for i in P:
            edge(g, i, add(g))
        for _ in range(a):
            large = [add(g) for _ in P]
            for j in range(p-1):
                y = add(g)
                for x in large:
                    edge(g, x, y)
            for i in P:
                edge(g, i, large[i if reset else 0])
        return g
    def ranks(g):
        # Given the chosen labels the leaf pairs and bipartite
        # blocks optimize separately.
        sizes = []
        for S in subs(P):
            forbidden = set().union(*(g[i] for i in S))
            sizes.append(p + sum(max(p-len(set(range(j, j+p)) & forbidden), p-1)
                                 for j in (6, 11))-len(forbidden & {3, 4, 5})+len(S))
        return sizes[0], max(sizes[1:])
    g = host(False)
    assert ranks(g) == ranks(host(True)) == (9, 7)
    for i in P:
        for x in list(g[i]):
            g[i].remove(x)
            g[x].remove(i)
            assert ranks(g) == (9, 8)
            edge(g, i, x)
    return sum(len(g[i]) for i in P)


def cycle_control():
    # Pentagon and one K(3,2) block. Test all allocations of
    # leaves, with a separate larger-shore point per label.
    F = graph(5, [(i, (i+1) % 5) for i in range(5)])
    answers = []
    for b in (1, 2, 3):
        count = 0
        for owners in product(range(b), repeat=5):
            # A larger shore is unavailable when the entire
            # smaller shore is taken, so these tests are necessary.
            if any({owners[v] for v in set(F)-S} != set(range(b))
                   for S in subs(F) if not any(F[x] & S for x in S)):
                continue
            g = graph(18, [(i, (i+1) % 5) for i in range(5)])
            for i in F:
                edge(g, i, 5+i)
                edge(g, 5+i, 15+owners[i])
            for i in range(10, 13):
                for j in [13, 14]:
                    edge(g, i, j)
                if i-10 < b:
                    edge(g, i, 15+i-10)
            X = set(range(5, 13))
            for i in range(15+b, 18):
                for x in X:
                    edge(g, i, x)
            # Treat saturated labels as part of W, pricing the
            # stricter deficit also whenever they occur alone.
            for S in subs(F):
                if any(F[x] & S for x in S):
                    continue
                for Y in subs({13, 14}):
                    for U in subs({15, 16, 17}):
                        T = S | Y | U
                        allowed = {x for x in X if not g[x] & T}
                        assert len(T)+len(allowed) <= 8-bool(U)
            count += 1
        answers.append(count)
    assert answers[0] and answers[1] and not answers[2]
    return answers


if __name__ == "__main__":
    print("pentagon feasible leaf allocations", cycle_control())
    print("passes, failures, inactive and active supported contacts, K4 rejects", traces())
    print("essential original contacts", essential())
