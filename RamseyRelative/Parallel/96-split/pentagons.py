"""Finite controls for Pentagons.md. Python 3.12, assertions enabled."""
from fractions import Fraction
from itertools import combinations, product

from check import forbidden, graph, safe, subsets


def collision():
    # Three root indicators and two extra indicators on each side.
    coins = (Fraction(0), Fraction(1, 2), Fraction(1))
    n = 0
    for rates in product(coins, repeat=7):
        a, b, c, d, e, f, g = rates
        p0 = (1-a)*(1-b)*(1-c)
        p1 = a*(1-b)*(1-c) + (1-a)*b*(1-c) + (1-a)*(1-b)*c
        r = (1-d)*(1-e)
        s = (1-f)*(1-g)
        expectation = 1-p0*(r+s-r*s)-p1*r*s
        # Enumerate sides directly, testing every possible cross edge.
        choices = [[0, 1] if p == coins[1] else [int(p)] for p in rates]
        trials = hits = 0
        for values in product(*choices):
            X = {i for i in (0, 1, 2, 3, 4) if values[i]}
            Y = {i for i in (0, 1, 2, 5, 6) if values[i]}
            trials += 1
            hits += any(i != j for i in X for j in Y)
        assert expectation == Fraction(hits, trials)
        n += 1
    print("collision probabilities", n)


def pool():
    """A separate incidence check for delta_x+delta_y+k <= 2.

    A crossing point has a nonempty subset of {L,K} on each side.
    The five top tests below only discard necessary-condition violations.
    """
    counted = 0
    S = (0, 1)
    for k in range(3):
        for d in product(range(3), repeat=6):
            if k + sum(d) > 2:
                continue
            dl, dk, extra = d[:2], d[2:4], d[4:]
            for rows in product(product(range(1, 4), repeat=2), repeat=k):
                L = [{j for j in range(k) if rows[j][s] & 1} for s in S]
                K = [{j for j in range(k) if rows[j][s] & 2} for s in S]
                if any(len(L[s] & K[s]) > 1 + extra[s] for s in S):
                    continue
                # A corner is a joint contact, possibly off the crossing list.
                possible = []
                for s in S:
                    common = L[s] & K[s]
                    possible.append(list(common) +
                                    ([-1-s] if len(common) < 1+extra[s] else []))
                for v in product(*possible):
                    counted += 1
                    # Two full L rows need an intersection, bare if unique.
                    if dl == (0, 0):
                        pair = L[0] & L[1]
                        if not pair or (len(pair) == 1 and pair.intersection(v)):
                            continue
                    ok = True
                    for s in S:
                        t = 1-s
                        # Can the opposite a,c both be blocked at the K top?
                        if dk[s] == extra[s] == 0:
                            missing = sum(not K[s] & B for B in (L[t], K[t]))
                            ok &= missing <= dl[s]
                        # Same at the L top. Opposite a has only dl[t] slots.
                        if dl[s] == extra[s] == 0:
                            missing = sum(not L[s] & B for B in (L[t], K[t]))
                            ok &= missing <= 1 + dk[s]
                            if dl[t] == 0:
                                ok &= bool(L[s] & L[t])
                        # The two full rows cannot meet only at both corners.
                        if dl[s] == dk[t] == 0 and v[s] == v[t]:
                            ok &= (L[s] & K[t]) != {v[s]}
                    assert not ok, (d, rows, v)
    print("pool incidence patterns", counted, "survivors 0")


def restrict(G, V):
    return {i: G[i] & V for i in V}


def local():
    # H has one root, two old contacts and one extra label per side.
    # The two additional ambient vertices are joined. Each sees its own
    # label and an arbitrary subset of the old contacts. No rank is assumed.
    T, H, V = {0, 1}, set(range(5)), set(range(7))
    sides = (5, 6)
    labels = ((2, 3), (2, 4))
    n = assignments = relaxed = 0
    optional = list(combinations(range(5), 2)) + list(product(sides, T))
    for E in subsets(optional):
        G = graph(V, E | {(5, 6), (5, 3), (6, 4)})
        if any(all(v in G[u] for u, v in combinations(Z, 2))
               for Z in combinations(V, 4)):
            continue
        F = forbidden(restrict(G, H))
        B = [forbidden(restrict(G, H | {s})) for s in sides]
        if any(not safe(set(row), b) for row, b in zip(labels, B)):
            continue
        n += 1
        pairs = tuple((i, j) for i in (2, 3) for j in (4, 5) if (i, j) != (2, 4))
        # Site numbers 2,3 on shore 0 and 4,5 on shore 1, in that order.
        alternatives = []
        for side, agents in enumerate(labels):
            choices = []
            for d in agents:
                N = G[d] & T
                bare = F if d == 2 else B[side]
                unit = {u for u in N if {u, d} in bare}
                row_list = []
                for A in subsets(N):
                    if not unit <= A:
                        continue
                    isolated = {u for u in A if not G[u] & A}
                    if any(v in G[u] and not ({u, v} <= A or {u, v} & isolated)
                           for u, v in combinations(N, 2)):
                        continue
                    row_list.append((A, isolated))
                choices.append(row_list)
            feasible = []
            for (A, I), (C, J) in product(*choices):
                d, e = agents
                if d not in G[e] or G[d] & G[e] & T <= I | J:
                    feasible.append((A, C))
            alternatives.append(feasible)
        for left, right in product(*alternatives):
            rows = {j: A for j, A in enumerate(left + right, 2)}
            if any(rows[i] & rows[j] for i, j in pairs):
                continue
            assignments += 1
            relaxed += any({d, u} in F and u not in rows[j]
                           for d, j in ((3, 3), (4, 5)) for u in G[d] & T)
            out = graph(range(6), list(pairs) + ([(0, 1)] if 1 in G[0] else []) +
                        [(j, u) for j, A in rows.items() for u in A])
            outF = forbidden(out)
            for S in subsets(out):
                if not safe(S, outF):
                    continue
                used = S - T
                old = S & T
                if not used:
                    assert safe(old, F)
                elif used == {2, 4}:
                    assert safe(old | {2}, F)
                else:
                    side = int(min(used) >= 4)
                    assert all((v >= 4) == side for v in used)
                    restored = old | {labels[side][j % 2] for j in used}
                    assert safe(restored, B[side])
    assert relaxed > 0
    print("local inputs", n, "assignments", assignments, "relaxed", relaxed)


def model():
    # Two cycles sharing the tip z and their central witness h.
    roots, X = set("pqr"), set("ij")
    H = roots | X | {"z", "h"}
    E = [("x", "y")] + list(product(roots, X))
    F = {}
    for s in "xy":
        a, b, c, v = (j+s for j in "abcv")
        F[s] = {a, b, c}
        cycle = [a, b, "z", c, v]
        H.update(cycle)
        E.extend(product([s], cycle))
        E.extend(product([c], X))
        for j, (l, r) in enumerate(zip(cycle, cycle[1:]+cycle[:1])):
            w = str(j)+s if j else "h"
            H.add(w)
            E.extend([(l, r), (l, w), (r, w)])
    G = graph(H | {"x", "y"}, E)
    forbidden(G)
    R = H - F["x"] - F["y"] - {"z"}
    T = R-X-roots

    def rank(V, domain):
        # Split on a vertex of a remaining forbidden set.
        def go(remaining, bad):
            if not bad:
                return len(remaining)
            if any(not f for f in bad):
                return -1000
            u = next(iter(min(bad, key=len)))
            return max(go(remaining-{u}, {f for f in bad if u not in f}),
                       1+go(remaining-{u}, {f-{u} for f in bad}))
        return go(V, {f for f in forbidden(domain) if f <= V})

    units = forbidden(restrict(G, H))
    q = rank(R, restrict(G, H))
    for s in "xy":
        assert all({i, u} in units for i in X for u in roots | {"c"+s})
    Enew = []
    Enew.extend((u, v) for u, v in combinations(T, 2) if u in G[v])
    V = set(T)
    sites = {}
    ranks = []
    for s in "xy":
        ambient = restrict(G, H | {s})
        ranks.append(rank(R | F[s] | {"z"}, ambient))
        agents = roots | {"a"+s, "c"+s}
        assert not any(u in G[v] for u, v in combinations(agents, 2))
        sites[s] = {(s, u) for u in agents}
        V |= sites[s]
        for site in sites[s]:
            d = site[1]
            A = G[d] & T
            if "h" in A:
                assert not A & G["h"] and {d, "h"} not in units
                A.remove("h")
            Enew.extend((site, u) for u in A)
    Enew.extend((i, j) for i, j in product(sites["x"], sites["y"]) if i[1] != j[1])
    out = graph(V, Enew)
    B = forbidden(out)
    assert all({i, j} in B for i, j in product(sites["x"], sites["y"]) if i[1] != j[1])
    target = rank(V, out)
    print("coupled model", len(R), q, ranks, len(V), target)
    assert len(V) == len(R)+5
    assert max(ranks) <= q+1 and target <= q+1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    model()
    pool()
    collision()
    local()
