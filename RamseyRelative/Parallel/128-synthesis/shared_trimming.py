"""Physical tests of SharedTrimming. No search for Ramsey extremizers."""
from itertools import combinations
from random import Random

from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from hub_placement import install
from marked_vertex_returns import safe
from mixed_contact_trees import passes


def controls():
    # A pentagon with an optional independent position.
    edges = [(i, (i+1) % 5) for i in range(5)]
    for a in [2, 3]:
        r = a+3
        for bad in (0, 1):
            g = graph(r*2+a, [])
            for i in range(r):
                for x in range(r, r+a+bad):
                    edge(g, i, x)
                if i >= bad:
                    edge(g, i, r+a+i)
            core = set(range(r, r+a+bad))
            rows = {i+len(g): g[i]-core for i in range(r)}
            out = install(g, rows, [(i+len(g), j+len(g)) for i, j in edges])
            F = conflicts(g)
            old = [S for S in subs(g) if safe(F, S)]
            assert max(map(len, old)) == r+a
            assert all(max(len(S) for S in old if i in S) == r for i in range(r))
            for R in rows.values():
                assert max(len(S) for S in old if not S & R) == r+a-bool(R)
            new = conflicts(out)
            possible = [U for U in subs(rows) if safe(new, U)]
            assert max(map(len, possible)) == a
            cap = max(len(T)+len(U) for T in old for U in possible
                      if safe(new, T | U))
            assert cap == r+a+bad
            yield a, bad, cap


def joint():
    rng = Random(151)
    trials = tips = trimmed = repeated = 0
    for _ in range(100):
        H = graph(8, [])
        for i, j in combinations(H, 2):
            common = H[i] & H[j]
            if rng.random() < .45 and not any(H[x] & common for x in common):
                edge(H, i, j)
        F = conflicts(H)
        selections = [T for T in subs(H) if safe(F, T)]
        C = max(map(len, selections))
        d = {i: C-max(len(T) for T in selections if i in T) for i in H}
        # Test the return directly even at depths below the theorem's cutoff.
        for _ in range(15):
            src = {i: rng.randrange(8) for i in range(8, 11)}
            B = set(src.values())
            if not safe(F, B):
                continue
            rows = {v: {x for x in H[i] if rng.random() < .7} for v, i in src.items()}
            D = set().union(*(H[i]-rows[v] for v, i in src.items()))
            extra = set().union(*(H[i] & H[j] for i, j in combinations(B, 2)
                                  if j in H[i]))
            tips += bool(extra-D)
            D |= extra
            cost = max(len(T) for T in selections if T <= D)
            trimmed += cost < len(D)
            repeated += len(B) < len(src)
            G = install(H, rows, [])
            full = conflicts(G)
            for T in selections:
                if T & B or not all(passes(H, R, T) for R in rows.values()):
                    continue
                assert safe(full, T | set(rows))
                assert safe(F, (T-D) | B)
                assert len(T)+len(B)-cost <= C-max(d[i] for i in B)
                trials += 1
    assert min(trials, tips, trimmed, repeated) > 0
    return trials, tips, trimmed, repeated


def projections():
    from itertools import product
    # A pentagon template. Each shared contact pair forms a triangle
    # with every request. Request zero has no private leaf.
    r, a = 5, 2
    pairs = [(5, 6), (7, 8), (9, 10)]
    H = graph(15, pairs)
    for i in range(r):
        for x in range(5, 11):
            edge(H, i, x)
        if i:
            edge(H, i, i+10)
    F = conflicts(H)
    T = set(range(5, 15))
    assert safe(F, T)
    J = [(15+i, 15+(i+1) % r) for i in range(r)]
    count = 0
    # Every maximal pentagon choice avoiding position zero.
    for choices in product([(1, 3), (1, 4), (2, 4)], repeat=len(pairs)):
        rows = {15: set(), **{15+i: {10+i} for i in range(1, r)}}
        for pair, chosen in zip(pairs, choices):
            for i in chosen:
                rows[15+i].update(pair)
        out = install(H, rows, J)
        assert safe(conflicts(out), T | {15})
        for projection in product(*pairs):
            assert len(set(projection)) == a+1
            assert all(x in rows[16] | rows[19] for x in projection)
            assert safe(F, (T-set(projection)) | {0})
            count += 1
    return count


if __name__ == "__main__":
    print("triangle projections", projections())
    print("returns, extra tip bills, rank savings, repeated assignments", joint())
    print("independence, extra core point, output cap", list(controls()))
