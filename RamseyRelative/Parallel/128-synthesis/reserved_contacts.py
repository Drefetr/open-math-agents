"""Checks for ReservedContacts. No Ramsey search."""
from itertools import permutations
from random import Random

from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from hub_placement import install
from marked_vertex_returns import safe


def physical(marked, new):
    # Five positions in cycle order. 0,2 form the reserve.
    D = {5, 6, 7}
    H = graph(12+marked, [])
    for i in range(5):
        for x in D:
            if not (new and i == 1 and x == 6):
                edge(H, i, x)
        if i != 2:
            edge(H, i, {0: 8, 1: 9, 3: 10, 4: 11}[i])
    if marked:
        edge(H, 5, 8)
        edge(H, 0, 12)
    if new:
        # Compensate for the lost constraint at 1 with a new private leaf.
        H[len(H)] = set()
        edge(H, 1, len(H)-1)
    F = conflicts(H)
    old = [T for T in subs(H) if safe(F, T)]
    C = max(map(len, old))
    assert all(max(len(T) for T in old if i in T) <= C-2 for i in range(5))
    J = [(20+i, 20+(i+1) % 5) for i in range(5)]
    private = {20+i: H[i]-D for i in range(5)}
    rows = {20+i: private[20+i] | {x} for i, x in enumerate([5, 6, 5, 6, 7])}
    if marked:
        assert 8 in H[5] & rows[20]
    if new:
        assert 6 not in H[1] and 6 in rows[21]
    caps = []
    for menu in [private, rows]:
        out = install(H, menu, J)
        K = conflicts(out)
        assert {e for e in K if e <= H.keys()} == F
        caps.append(max(len(T)+len(U) for U in subs(menu) if safe(K, U)
                        for T in old if safe(K, U | T)))
    assert caps[0] > C and caps[1] == C
    return C, caps


def assignment():
    rng = Random(151)
    good = bad = 0
    for _ in range(200):
        a, h = rng.choice([(3, 2), (3, 3), (4, 3)])
        sizes = sorted(rng.randint(1, a) for _ in range(h))
        p = a+sum(sizes)+rng.randrange(3)
        chance = rng.random()
        ok = [{i for i in range(p) if rng.random() < chance} for _ in range(a+1)]
        pins = sorted(ok, key=len)[-h:]
        if any(len(S) < sum(sizes[:j]) for j, S in enumerate(pins, 1)):
            assert any(sum(p-len(S) >= p+1-sum(sizes[:j]) for S in ok)
                       >= a+2-j for j in range(1, h+1))
        # Hall over unions of entire colour classes.
        feasible = any(all(len(set().union(*(ok[order[i]] for i in B)))
                           >= sum(sizes[i] for i in B)
                           for B in subs(range(h)))
                       for order in permutations(range(a+1), h))
        if not feasible:
            assert any(sum(p-len(S) >= p+1-sum(sizes[:j]) for S in ok)
                       >= a+2-j for j in range(1, h+1))
            bad += 1
        else:
            good += 1
    assert good and bad
    return good, bad


def folding():
    from itertools import combinations
    from mixed_contact_trees import passes
    rng = Random(2026)
    accepted = rejected = saved = 0
    for _ in range(240):
        R, Z = set(range(5)), {5, 6}
        H = graph(8, [])
        for y in R:
            edge(H, 7, y)
        for x in Z:
            if rng.random() < .7:
                edge(H, 7, x)
        for x, y in combinations(range(7), 2):
            if x in Z:
                continue
            common = H[x] & H[y]
            if rng.random() < .36 and not any(H[v] & common for v in common):
                edge(H, x, y)
        F = conflicts(H)
        X = {y for y in R if H[y] & Z}
        bare = {y for y in R if not H[y] & H[7]}
        colour = {y: 0 for y in X}
        todo = list(X)
        possible = not X & bare
        while todo:
            y = todo.pop()
            for z in H[y] & R:
                if z not in colour:
                    colour[z] = 1-colour[y]
                    todo.append(z)
                elif colour[z] == colour[y]:
                    possible = False
        def works(S):
            return (not S & X and all(not passes(H, S | Z, T) or
                    safe(F, T | {7}) for T in subs(R)))
        assert possible == any(works(S) for S in subs(R))
        if possible:
            assert works({y for y in R if colour.get(y, 1)})
            saved += bool(X)
            accepted += 1
        else:
            rejected += 1
    assert accepted and rejected and saved
    return accepted, rejected, saved


if __name__ == "__main__":
    print("folding: accepted, rejected, rescued", folding())
    print("cap, stripped and reserved", [physical(m, n) for m in (0, 1) for n in (0, 1)])
    print("feasible and obstructed", assignment())
