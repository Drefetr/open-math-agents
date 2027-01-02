"""Direct finite checks of MixedContactTrees. No Ramsey order search."""
from collections import Counter
from itertools import combinations
from random import Random

from contact_tables import add, edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from remote_tips import triangles
from return_joins import induced


def safe(bans, S):
    return all(not e <= S for e in bans)


def row(g, U):
    return set().union(*(g[x] for x in U))


def records(g, U, bans):
    R = row(g, U)
    bad = {e for e in bans if e <= R}
    for v in R:
        if any(frozenset((v, i)) in bans for i in U):
            bad.update(frozenset((v, w)) for w in g[v] & R)
    return bad


def passes(g, R, T):
    return all(g[x] & R and not g[x] & R & T for x in R & T)


def install(g, P, tree, S, T):
    out = induced(g, set(g)-P)
    for i, R in enumerate([S, T]+[row(g, e) for e in tree], 1):
        out[-i] = set()
        for v in R:
            edge(out, -i, v)
    edge(out, -1, -2)
    return out


def bill(g, U, V, bans, rng, stats):
    A, B = row(g, U), row(g, V)
    X = A & B
    D = set()
    for x, y in combinations(sorted(X), 2):
        if x in g[y] and g[x] & g[y]:
            D.add(rng.choice([x, y]))
    F = X-D
    m = 0
    for x, y in combinations(sorted(F), 2):
        if x in F and y in F and y in g[x]:
            assert not g[x] & g[y]
            F -= {x, y}
            m += 1
    sides = [U, V]
    E = [{min(e-X) for e in records(g, H, bans) if e-X} for H in sides]
    budgets = [len(H)-1-len(D)-m-len(Z) for H, Z in zip(sides, E)]
    if sum(budgets) < len(F):
        return
    if min(budgets) < 0:
        i = budgets.index(min(budgets))
        sides[i] = {min(sides[i])}
        R = [row(g, H)-X-Z for H, Z in zip(sides, E)]
        R[i] = row(g, sides[i])
        stats["unbalanced"] += 1
    else:
        L = set(sorted(F)[:budgets[1]])
        R = [(A-X-E[0]) | L, (B-X-E[1]) | (F-L)]
        stats["balanced"] += 1
    assert not R[0] & R[1]
    stats["matched bills"] += bool(m)
    for H, S in zip(sides, R):
        assert safe(bans, S)
        for T in subs(set(g)-set(range(4))):
            if safe(bans, T) and passes(g, S, T):
                lost = T & (row(g, H)-S)
                assert len(lost) < len(H) and safe(bans, (T-lost) | H)


def trials():
    rng = Random(151)
    stats = Counter()
    P = set(range(4))
    for _ in range(600):
        g = graph(9, [])
        for x, y in combinations(g, 2):
            if y in P or rng.random() > .42:
                continue
            X = g[x] & g[y]
            if not any(g[v] & X for v in X):
                edge(g, x, y)
        bans = conflicts(g)
        U = set(rng.sample(range(4), rng.randint(1, 3)))
        bill(g, U, P-U, bans, rng, stats)
        tree, seen = [], {0}
        while seen != P:
            options = [{x, y} for x in seen for y in P-seen
                       if not records(g, {x, y}, bans)]
            if not options:
                break
            tree.append(rng.choice(options))
            seen |= tree[-1]
        if seen != P:
            continue
        W = set(g)-P
        S = rng.choice([R for R in subs(W-g[0]) if safe(bans, R)])
        out = install(g, P, tree, g[0], S)
        after = conflicts(out)
        cap = max(len(T) for T in subs(g) if safe(bans, T))
        excess = False
        for J in subs(out):
            if not safe(after, J):
                continue
            T = J & W
            assert safe(bans, T)
            edges = [e for i, e in enumerate(tree, 3) if -i in J]
            if edges:
                restored = T | set.union(*edges)
                assert safe(bans, restored) and len(restored) >= len(J)
                stats["forest"] += 1
            if len(J) > cap:
                assert not edges and J-W == {-2} and len(T) == cap
                assert passes(g, S, T)
                excess = True
                eligible = {i for i in P if all(g[v] & S == set()
                            for v in g[i] & S if not g[v] & g[i])}
                assert all(len(row(g, H) & (T-S)) >= len(H) for H in subs(eligible))
        stats["maximum" if excess else "gain"] += 1
    assert all(stats[k] for k in ("unbalanced", "balanced", "matched bills",
                                  "forest", "maximum", "gain"))
    return dict(stats)


def physical(t, q):
    bits = (2*q-1).bit_length()
    assert t % 2 == 0 and t*t+2*t*bits < q
    g = graph(1, [])
    blocks = [[add(g) for _ in range(2*q+1)] for _ in range(t)]
    pendant = {}
    edge(g, blocks[0][0], blocks[1][0])
    for block in blocks:
        for x in block:
            edge(g, 0, x)
            pendant[x] = add(g)
            edge(g, x, pendant[x])
        for _ in range(t):
            z = add(g)
            for x in block:
                edge(g, z, x)
        for b in range(bits):
            for _ in range(t):
                u, v = add(g), add(g)
                edge(g, u, v)
                for i, x in enumerate(block[1:]):
                    edge(g, x, (u, v)[(i >> b) & 1])
    for A, B in combinations(blocks, 2):
        for _ in range(t):
            u, v = add(g), add(g)
            edge(g, u, v)
            for x in A:
                edge(g, u, x)
            for y in B:
                edge(g, v, y)
    W = set(g)-g[0]-{0}
    assert triangles(g) == {frozenset((0, blocks[0][0], blocks[1][0]))}
    out = induced(g, W)
    def site(R):
        x = len(g)+len(out)
        out[x] = set()
        for y in R:
            edge(out, x, y)
        return x
    for block in blocks:
        for x in block[1:]:
            site((g[block[0]] | g[x]) & W)
        for x, y in combinations(block[1:], 2):
            R = (g[x] | g[y]) & W
            assert sum(len(g[v] & R) for v in g[x] & W) >= t
    for A, B in zip(blocks[::2], blocks[1::2]):
        ports = []
        for i in (1, q+1):
            R = set()
            for block in (A, B):
                H = block[i:i+q]
                R.update(pendant[x] for x in H)
                assert len((row(g, H) & W)-R) < q
            ports.append(site(R))
        edge(out, *ports)
    assert triangle_free(out) and len(out) == len(g)-1
    return len(g), len(out)


if __name__ == "__main__":
    print(trials())
    print("orders", physical(2, 32), physical(4, 88))
