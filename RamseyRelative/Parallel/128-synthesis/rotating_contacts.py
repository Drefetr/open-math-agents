"""Finite diagnostics for RotatingContacts. No Ramsey table needed."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def resource_rounds(n):
    # Pad the incidence graph to regularity and extract perfect matchings.
    edges = list(combinations(range(n), 2))
    p = n - 1
    m = len(edges)
    a = [Counter() for _ in edges]
    for j, e in enumerate(edges):
        for i in e:
            a[i][j] = 1
    dummies = iter(i for i in range(n, m) for _ in range(p))
    for j in range(m):
        for _ in range(p-2):
            a[next(dummies)][j] += 1
    assert next(dummies, None) is None
    out = {}
    for r in range(p):
        match = {}

        def augment(i, seen):
            for j, load in a[i].items():
                if not load or j in seen:
                    continue
                seen.add(j)
                if j not in match or augment(match[j], seen):
                    match[j] = i
                    return True
            return False

        for i in range(m):
            assert augment(i, set())
        for j, i in match.items():
            a[i][j] -= 1
            if i < n:
                u, v = edges[j]
                out[i, u+v-i] = r
    for i in range(n):
        assert {out[i, j] for j in range(n) if i != j} == set(range(p))
    for i, j in edges:
        assert out[i, j] != out[j, i]
    return out


def random_traces(rng):
    trials = 0
    for n in (3, 5, 8, 12):
        schedule = resource_rounds(n)
        p = n-1
        for _ in range(150):
            # Random independent sets on individual four-vertex paths.
            x, y = set(), set()
            size = 0
            for i, j in schedule:
                mask = rng.choice((0, 1, 2, 4, 8, 5, 9, 10))
                if (j, i) in x:
                    mask &= ~1
                if mask & 1:
                    x.add((i, j))
                if mask & 8:
                    y.add((i, j))
                size += mask.bit_count()
            used = 0
            for i in range(n):
                veto = {schedule[u, v] for u, v in x if u == i}
                if any(u == i for u, v in y):
                    veto = set(range(p))
                used += p-len(veto)
            assert used+size <= 2*p*n
            trials += 1
    print("Resource schedules and exterior traces:", trials)


def mixed_block():
    # One bundle containing many disjoint marked pairs. Every pair can
    # be live alone, but a second would contain an off-diagonal bare edge.
    h = 5
    left = range(h)
    right = range(h, 2*h)
    live = set()
    for mask in range(1 << (2*h)):
        S = {i for i in range(2*h) if mask >> i & 1}
        if any(i+h != j for i in S.intersection(left) for j in S.intersection(right)):
            continue
        pairs = {i for i in left if {i, i+h} <= S}
        assert len(pairs) <= 1
        live.update(pairs)
        if pairs:
            assert S.intersection(left)
    assert len(live) == h


def force(P, owners, r):
    ans = [list(row) for row in P]
    for i in owners:
        j = ans[i].index(r)
        ans[i][0], ans[i][j] = ans[i][j], ans[i][0]
    return tuple(tuple(row) for row in ans)


def coupling():
    p = 3
    rows = list(permutations(range(p)))
    for j in (2, 3):
        owners = range(j)
        law = Counter()
        for P in product(rows, repeat=3):
            Q = force(P, owners, 0)
            law[Q] += 1
            for i in range(3):
                for b in range(p):
                    if i not in owners or (b != 0 and P[i][b] != 0):
                        assert P[i][b] == Q[i][b]
        assert set(law.values()) == {p**j}
        assert len(law)*p**j == len(rows)**3
    print("Forcing coupling for pair and triple events passed")


def fixed_witness(rng):
    for n in (5, 9, 13):
        for _ in range(100):
            E = [e for e in combinations(range(n), 2) if rng.randrange(2)]
            absent = {(i, j) if rng.randrange(2) else (j, i) for i, j in E}
            paths = list(permutations(range(n), 2))
            S = {(i, j, v) for i, j in paths
                 for v in ("xv" if (i, j) in absent else "u")}
            assert len(S) == len(paths)+len(E)
            for i, j in paths:
                assert all(not {(i, j, u), (i, j, v)} <= S
                           for u, v in zip("xuv", "uvy"))
                assert not {(i, j, "x"), (j, i, "x")} <= S
                if (i, j) not in absent:
                    assert (i, j, "x") not in S
                assert (i, j, "y") not in S
    print("Fixed-row path witnesses passed")


if __name__ == "__main__":
    rng = Random(151)
    random_traces(rng)
    mixed_block()
    coupling()
    fixed_witness(rng)
