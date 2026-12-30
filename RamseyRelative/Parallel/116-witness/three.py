"""One deleted label and three sites. Python 3.10+, assertions enabled."""
from itertools import combinations, product
from check116 import audit, build, cap, independent, mask, members, record, safe
from check import edge, subsets
from paths import neighbours


def arm(L, M, T, forced):
    # Force bare spokes on the non-tip shore, then take every available tip.
    X = forced & ~T
    while True:
        blocked = neighbours(L, X)
        more = neighbours(M, blocked) & ~X
        if not more:
            break
        X |= more
    if blocked & forced:
        return None
    row = X | (T & ~blocked)
    assert independent(L, row) and not forced & ~row
    assert all(not (M[i] & ~row) for i in range(len(M)) if not mask(i) & row)
    return row


def abstract():
    # Two tips, two private contacts per arm. Enumerate even unrealizable
    # support flags. Brute force all copied rows, allowing marked spokes.
    T = mask(0, 1)
    states = []
    for flags in product(range(3), repeat=4):
        L, M = [0]*4, [0]*4
        for f, (i, j) in zip(flags, product(range(2), range(2, 4))):
            if f:
                edge(L, i, j)
            if f == 2:
                edge(M, i, j)
        for forced in subsets(15):
            if not independent(L, forced):
                continue
            row = arm(L, M, T, forced)
            choices = set()
            for copied in subsets(15):
                bare = sum(mask(i) for i in members(copied) if not L[i] & copied)
                if forced & ~bare:
                    continue
                # Can a supported pair be selected with this site?
                if any(M[i] & mask(j) and not (bare & mask(i, j))
                       and mask(i, j) & ~copied for i, j in combinations(range(4), 2)):
                    continue
                choices.add(bare & T)
            assert bool(choices) == (row is not None)
            if choices:
                assert row & T in choices and all(not c & ~row for c in choices)
            states.append((row, choices))
    successes = 0
    for (a, ca), (b, cb) in product(states, repeat=2):
        feasible = any(i | j == T for i in ca for j in cb)
        assert feasible == (a is not None and b is not None and (a | b) & T == T)
        successes += feasible
    print("Single arms", len(states), "pairs", len(states)**2, "feasible", successes)


def rows(g, E):
    T = g[0] & g[1] & E
    result = [g[3] & g[4] & E]
    for r, c in ((1, 2), (0, 5)):
        P = g[r] & E
        bare = sum(mask(i) for i in members(P) if not g[i] & g[r])
        L, _, M = record(g, E, P)
        row = arm(L, M, T, bare | (P & g[c]))
        if row is None:
            return None
        result.append(row)
    return None if T & ~(result[1] | result[2]) else result


def linked(t):
    g, A, B, H0, Q, _, su, sx = build(t, True)
    D = (1 << len(g)) - (1 << 15)
    q0 = Q & -Q
    assert [mask(i) for i in members(D) if rows(g, D ^ mask(i)) is not None] == [q0]
    E = D ^ q0
    site_rows = rows(g, E)
    p = mask(15)
    assert site_rows == [H0 | p, A | p | (Q ^ q0), B | (Q ^ q0)]
    for root, centre in ((1, su), (0, sx)):
        _, W, _ = record(g, E, E & g[root])
        s, q = next(members(centre)), next(members(q0 << 1))
        assert W == {(q, s): mask(16), (s, q): mask(16)}
    h = [row & E if mask(i) & E else 0 for i, row in enumerate(g)]
    for i, row in enumerate(site_rows):
        assert independent(h, row)
        for j in members(row):
            edge(h, i, j)
    V = E | mask(0, 1, 2)
    audit(h, V)
    assert all(not h[i] & h[j] for i in range(3) for j in members(h[i]))
    for I in subsets(7):
        back = mask(2, 5, 3) | sum(mask((4, 1, 0)[i]) for i in members(I))
        assert back.bit_count() == 3 + I.bit_count()
        for i, j in combinations(members(E | back), 2):
            if not g[i] & mask(j):
                continue
            tips = g[i] & g[j]
            if not tips:
                assert not safe(h, V, I | (mask(i, j) & E))
            for k in members(tips & (E | back)):
                if k > j:
                    assert not safe(h, V, I | (mask(i, j, k) & E))
    assert len(h) - V.bit_count() == 13
    value = cap(h) - 13
    assert value == t+27
    print(t, "deletions tested", D.bit_count(), "only q0", "patterns", 8,
          "order", V.bit_count(), "cap", value)


if __name__ == "__main__":
    abstract()
    for t in (21, 24, 32):
        linked(t)
