"""Direct and factored checks of CandidateReset. Standard library only."""
from itertools import combinations, product
from random import Random
from contact_tables import add, edge, rank, realize, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from matched_wiring import matching


def safe(s, bans):
    return not any(e <= s for e in bans)


def compatible(g, row, s):
    return all(g[v] & row and not g[v] & row & s for v in row & s)


def reduced(q, k):
    S = set(q)
    assert len(S)-rank(q, S) >= k
    for v in sorted(q):
        if len(S)-1-rank(q, S-{v}) >= k:
            S.remove(v)
    assert len(S)-rank(q, S) == k and len(S) <= 2*k
    assert all(rank(q, S-{v}) == len(S)-k for v in S)
    return S


def trial(rng, k, marked):
    # Owner 2 has only candidate neighbours. B={6,7}. Marked D
    # can lose support at 6 and regain it through the full row.
    H = graph(8, [(2, 6), (2, 7)])
    W, D = set(range(6)), {0, 1}
    if marked:
        for i, j in [(0, 1), (0, 6), (1, 6)]:
            edge(H, i, j)
    for i, j in combinations(H, 2):
        if 2 in (i, j) or {i, j} in [D, {6, 7}]:
            continue
        common = H[i] & H[j]
        if rng.random() < .38 and not any(H[z] & common for z in common):
            edge(H, i, j)
    old = conflicts(H)
    good = [s for s in subs(H) if safe(s, old)]
    p = 1+k
    c = max(max(map(len, good)), p+max(len(s) for s in good if compatible(H, D, s)))
    q = graph(5, [(i, (i+1) % 5) for i in range(5)])
    rows = {}
    for i in q:
        rows[i] = rng.choice([s for s in subs(W) if safe(s, old)
                              and all(not s & rows[j] for j in q[i] if j < i)])

    def installation(S, f):
        g = {v: H[v] & W for v in W}
        ids = {i: add(g) for i in S}
        for i in S:
            for v in rows[i]:
                edge(g, ids[i], v)
            for j in q[i] & S:
                edge(g, ids[i], ids[j])
        for row in [D | {2}]+[D]*f:
            v = add(g)
            for z in row:
                edge(g, v, z)
        bans = conflicts(g)
        actual = max(len(s) for s in subs(g) if safe(s, bans))
        family = {s for s in subs(W) if safe(s, bans)}
        assert all(s in good for s in family)
        def available(s):
            return rank(q, {i for i in S if compatible(H, rows[i], s)})
        predicted = max(len(s)+compatible(H, D | {2}, s)
                        +f*compatible(H, D, s)+available(s) for s in family)
        assert actual == predicted
        return actual, family, available

    first, before, _ = installation(set(q), 1)
    S = reduced(q, k)
    a = rank(q, S)
    last, after, avail = installation(S, p-a)
    assert after <= before
    assert (last <= c) == all(len(s)+avail(s) <= c for s in after if len(s) > c-a)
    assert first > c or last <= c
    return int(first <= c), int(last <= c), int(after < before)


def pattern(t):
    labels = set(range(t))
    links = [{i} for i in labels]+[set(e) for e in combinations(labels, 2)]
    U = set(range(len(links)))
    d = {s: t-matching([links[i] for i in s]) for s in subs(U)}
    for s in d:
        assert all(0 <= d[s]-d[s | {i}] <= 1 for i in U-s)
        assert t-len(set().union(*(links[i] for i in s))) <= d[s]
    for i, j in combinations(labels, 2):
        v = links.index({i, j})
        for z in (i, j):
            s = frozenset(labels-{z} | {v})
            assert d[s] == 0 and {w for w in s if z in links[w]} == {v}
    if t == 2:
        # Small physical check of the profile and opposite releases.
        g, c0 = realize(d, U)
        B = [add(g) for _ in labels]
        for u, linked in enumerate(links):
            for i in linked:
                edge(g, u, B[i])
        for b in B:
            x = add(g)
            edge(g, x, b)
            for _ in range(3):
                edge(g, x, add(g))
        assert triangle_free(g) and rank(g, set(g)) == c0+6
        for b in B:
            h = {v: g[v].copy() for v in g}
            h[b].remove(2)
            h[2].remove(b)
            edge(h, *B)
            assert triangle_free(h) and rank(h, set(h)) == c0+7
    return len(d)


def reset():
    # Two pentagons with two labels apiece. Check all owner/leaf states
    # by the number of selected leaves and whether the owner is present.
    Q = graph(10, [(i, i+1 if i % 5 != 4 else i-4) for i in range(10)])
    labels = [0, 2, 5, 7]
    S = set(Q)-set(labels)
    p, t = 12, 4
    q = rank(Q, S)
    f = p-q
    best = -1
    for state in product([-1, 0, 1, 2, 3], repeat=t):
        leaves = {labels[i] for i, v in enumerate(state) if v > 0}
        U = {s for s in S if not Q[s] & leaves}
        extra = rank(Q, U)
        stars = sum(1 if z == -1 else z for z in state)
        assert stars+2*extra <= p
        packets = sum(z != -1 and all(j == i or w < 1 for j, w in enumerate(state))
                      for i, z in enumerate(state))
        # Empty U-tip trace in G0 maximizes when a packet is selected.
        clear_branch = stars+extra+packets+f*(not leaves)-t
        best = max(best, stars+extra, clear_branch)
    assert best == p and len(S)-q == 2


if __name__ == "__main__":
    rng = Random(151)
    outcomes = [trial(rng, 1+i % 3, i % 2) for i in range(36)]
    print("36 template reductions (feasible before, after, smaller families):",
          list(map(sum, zip(*outcomes))))
    assert any(a for a, b, c in outcomes)
    print("Matching profiles checked:", sum(pattern(t) for t in (2, 3, 4)))
    reset()
    print("Physical opposition and 625 reset states passed")
