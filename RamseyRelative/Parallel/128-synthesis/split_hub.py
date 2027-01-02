"""Checks of SplitHub on physical graphs, with no Ramsey search."""
from itertools import combinations, product
from collections import Counter
from contact_tables import add, edge, subs
from heavy_wiring import graph
from exterior_rows import conflicts
from return_joins import induced
from candidate_reset import safe


def physical(r, omitted, stats):
    # 0 is the hub. Each centre reaches one marked point of its chosen colour.
    D = range(1, r+1)
    g = graph(r+1, [])
    for i in range(r+1):
        cycle = [add(g) for _ in range(5)]
        if not i:
            L = cycle
        for x, y in zip(cycle, cycle[1:]+cycle[:1]):
            edge(g, x, y)
            edge(g, i, x)
            z = add(g)
            edge(g, z, x)
            edge(g, z, y)
    B = {add(g)}
    edge(g, 0, next(iter(B)))
    colours = [set(L[::2][:2]), {L[1], L[3]}, {L[4]}]
    for i in D:
        z = add(g)
        edge(g, z, i)
        edge(g, z, min(colours[omitted[i-1]]))
    for i, j in combinations(D, 2):
        x, y = add(g), add(g)
        edge(g, i, x)
        edge(g, j, y)
        edge(g, x, y)
    bans = conflicts(g)
    for i, j in combinations(range(r+1), 2):
        assert not g[i] & g[j] and not safe(g[i] | g[j], bans)
    W = set(g)-set(range(r+1))
    h = induced(g, W)
    copies = {}
    for i in D:
        for a in (0, 1):
            v = len(g)+len(copies)
            copies[i, a] = v
            h[v] = set()
            if len(set(omitted)) == 1 and omitted[0] == 0:
                x = min(colours[0])
                U = B | (g[x] & set(L)) if not a else set(L)-g[x]-{x}
            else:
                U = colours[(omitted[i-1]+1+a) % 3] | (B if not a else set())
            for x in U | g[i]:
                edge(h, x, v)
    for i, j in product(D, D):
        a, b = copies[i, 0], copies[j, 1]
        if i != j and not h[a] & h[b] & W:
            edge(h, a, b)
    out = conflicts(h)
    assert len(h)-len(g) == r-1
    # A broken return has a forbidden clique as evidence. For any
    # given site choice we only need check its exterior part.
    assert all(e in out or any(f <= e for f in out) for e in bans if e <= W)
    for J in subs(copies.values()):
        if not safe(J, out):
            continue
        counts = Counter(i for (i, a), v in copies.items() if v in J)
        returns = set(counts)
        if 2 in counts.values():
            returns.add(0)
        assert len(returns) == len(J)
        for e in bans:
            if e & returns and e <= W | returns:
                assert not safe(J | (e & W), out)
                stats["clique tests"] += 1
    stats["outputs"] += 1


def match(rows):
    owner = {}

    def extend(i, seen):
        for x in rows[i]-seen:
            seen.add(x)
            if x not in owner or extend(owner[x], seen):
                owner[x] = i
                return True
        return False

    for i in range(len(rows)):
        extend(i, set())
    return {i: x for x, i in owner.items()}


def paths(stats):
    # First steps 0..5 use colours mod 3. Step 6 is bare.
    for base in [[{0, 1}, {1, 2}, {2, 3}, {3, 4}],
                 [{0, 3}, {1, 2, 3}, {0, 5, 6}, {2, 4, 5}]]:
        n = len(base)
        tests = {}
        for omitted in product(range(3), repeat=n):
            rows = [{x for x in row if x == 6 or x % 3 != a}
                    for row, a in zip(base, omitted)]
            M = match(rows)
            cost = min(n-len(U)+len(set().union(*(rows[i] for i in U)))
                       for U in subs(range(n)))
            assert len(M) == cost
            tests[omitted] = M
        minimum = min(map(len, tests.values()))
        for M in tests.values():
            N = tests[tuple(M.get(i, 0) % 3 for i in range(n))]
            records = [{6} if 6 in (M[i], N[i]) else {M[i], N[i]}
                       for i in M.keys() & N.keys()]
            assert all(s == {6} or len({x % 3 for x in s}) == 2 for s in records)
            used, paid = set(), 0
            for s in records:
                if not s & used:
                    used.update(s)
                    paid += 1
            assert 3*paid >= 2*minimum-n
            stats["path assignments"] += 1


if __name__ == "__main__":
    stats = Counter()
    for choice in product(range(3), repeat=3):
        physical(3, choice, stats)
    paths(stats)
    print(dict(stats))
