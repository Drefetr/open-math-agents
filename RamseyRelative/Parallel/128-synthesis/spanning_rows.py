"""Check the opening price and obstruction statements on small graphs."""
from itertools import combinations
from random import Random

from repeated_opening import links, safe, rank
from two_tables import subsets


def adj(V, G):
    return {x: {y for y in V if frozenset((x, y)) in G} for x in V}


def marked(x, G):
    return sum(1 for e in G if x in e and G[e])


def objective(V, G):
    N = adj(V, G)
    return (sum(bool(G[e]) for e in G), len(G), -sum(len(N[x])**2 for x in V))


def check(V, edges, totals, rng):
    G = links(edges, V)
    if any(e <= L for L in G.values() for e in G):
        return
    N = adj(V, G)
    C = rank(G, V)
    score = objective(V, G)
    priority = {x: (marked(x, G), len(N[x]), -sum(len(N[y]) for y in N[x])) for x in V}
    first = max(V, key=priority.get)
    for v in {first, rng.choice(sorted(V))}:
        D = {x for x in V if N[x] == N[v]}
        for w in {1, len(D)}:
            opened = {v} | set(sorted(D-{v})[:w-1])
            W = V-opened
            H = links(edges, W)
            L = adj(W, H)
            j = sum(not H[e] and bool(G[e]) for e in H)
            U = {x for x in V-D if priority[x] <= priority[v]}
            tests = [set(t) for t in combinations(W, C-w+1) if safe(set(t), H)]
            assert all(not T & D for T in tests)
            rows = {}
            for R in subsets(W):
                if not safe(R, G):
                    continue
                out = links([tuple(e) for e in H]+[(z, x) for z in opened for x in R], V)
                P = {x for e in H if e <= R for x in e}
                r = sum(1 for e in H if e <= R and not H[e])
                new = objective(V, out)
                assert new[0]-score[0] == w*(len(P)-marked(v, G))+r-j
                assert new[1]-score[1] == w*(len(R)-len(N[v]))
                missed = {i for i, T in enumerate(tests) if safe(T | opened, out)}
                assert missed == {i for i, T in enumerate(tests) if not T & (R-P)
                                  and not any(e <= T & R for e in H)}
                if new < score:
                    rows[frozenset(R)] = missed
                totals["rows"] += 1
            for x in U:
                misses = rows[frozenset(L[x])]
                assert misses == {i for i, T in enumerate(tests) if safe(T | {x}, H)}
                if marked(x, H) == marked(v, G) and not j and len(L[x]) == len(N[v]):
                    totals["convex ties"] += 1
            if w > 1:
                totals["twin openings"] += 1
            if not tests:
                continue
            is_core = all(rows.values())
            # Minimise by inclusion, retaining the same list for all centres.
            core = set(range(len(tests)))
            for i in sorted(core) if is_core else []:
                if all((core-{i}) & A for A in rows.values()):
                    core.remove(i)
            if is_core:
                totals["cores"] += 1
                assert len(core) >= len(N[v])-marked(v, G)//2
                for x in N[v]:
                    assert core & rows[frozenset(N[v]-{x})]
                for x in U:
                    assert any(safe(tests[i] | {x}, H) for i in core)
                if v == first and w == 1:
                    assert set().union(*(tests[i] for i in core)) == V-D
            for x in W:
                if w*marked(x, H) >= w*marked(v, G)+j:
                    continue
                totals["strict centres"] += 1
                accepts = core & rows[frozenset(L[x])]
                for Z in subsets(W):
                    if any(e <= Z for e in H) or not all(tests[i] & Z for i in accepts):
                        continue
                    shadow = set().union(*(L[y] for y in Z))
                    def contaminated(T):
                        blockers = [e-{x} for e in H if x in e and not H[e] and e-{x} <= T]
                        blockers.extend(e for e in H if x in H[e] and e <= T)
                        return bool(blockers) and all(e & shadow for e in blockers)
                    if any(contaminated(tests[i]) for i in core-accepts):
                        totals["contaminated"] += 1
                        continue
                    R = Z | (L[x]-shadow)
                    assert not is_core and not (rows[frozenset(R)] & core)
                    totals["repairs"] += 1


if __name__ == "__main__":
    rng = Random(151)
    totals = dict.fromkeys(["rows", "convex ties", "cores", "twin openings", "strict centres", "contaminated", "repairs"], 0)
    for n in range(4, 8):
        check(set(range(n)), [(x, (x+1) % n) for x in range(n)], totals, rng)
    for _ in range(140):
        V = set(range(7))
        check(V, [e for e in combinations(V, 2) if rng.random() < .38], totals, rng)
    print(totals)
    assert min(totals.values()) > 0
