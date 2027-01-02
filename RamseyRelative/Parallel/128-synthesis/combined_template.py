"""Physical checks of the combined-template construction."""
from itertools import combinations
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from hub_placement import install
from marked_vertex_returns import safe
from mixed_contact_trees import passes


def check(P, a, spare, adjacent=False):
    Q = graph(8, [(i, (i+1) % 8) for i in range(8)] +
              [(i, i+4) for i in range(4)])
    assert all(not Q[i] & Q[j] for i in Q for j in Q[i])
    alpha = max(len(S) for S in subs(Q) if not any(Q[i] & S for i in S))
    assert alpha == a+len(P)
    E = set(Q)-P-set().union(*(Q[i] for i in P))
    assert E == set(spare)
    sources = P | set(spare.values())
    H = {i: set() for i in sources}
    start = 10
    for i in sorted(sources):
        row = set(range(start, start+a+2))
        start += a+2
        for x in row:
            H[x] = set()
            edge(H, x, i)
        edge(H, start-1, start-2)
    if adjacent:
        i, j = sorted(set(spare.values()))
        edge(H, i, j)

    F = conflicts(H)
    C = (a+2)*len(sources)
    W = set(H)-P
    exterior = [T for T in subs(W) if safe(F, T)]
    for T in exterior:
        for I in subs(P):
            if safe(F, T | I):
                assert len(T)+len(I) <= C-a*bool((T | I) & sources)
    assert max(map(len, exterior)) == C
    labels = {v: Q[v] & P for v in set(Q)-P}
    rows = {100+v: set().union(*(H[i] for i in L)) if L else H[spare[v]]
            for v, L in labels.items()}
    edges = [(100+i, 100+j) for i, j in combinations(labels, 2) if j in Q[i]]
    old = {v: H[v] & W for v in W}
    out = install(old, rows, edges)
    G = conflicts(out)
    assert {e for e in G if e <= W} == {e for e in F if e <= W}
    assert len(out)-len(H) == len(Q)-2*len(P)
    for x, y in edges:
        assert not out[x] & out[y]

    # Enumerate actual safe exterior sets and independent site sets.
    # All remaining conflicts are between a site and its row.
    patterns = []
    for U in subs(rows):
        if not safe(G, U):
            continue
        I = set().union(*(labels[x-100] for x in U))
        active = [e-U for e in G if e & U and e <= (W | U)]
        patterns.append((U, I, active))
    counts = [0, 0, 0]
    cap = 0
    for T in exterior:
        for U, I, active in patterns:
            allowed = safe(active, T)
            assert allowed == all(passes(H, rows[x], T) for x in U)
            if not allowed:
                continue
            counts[2 if I else int(bool(U))] += 1
            if I:
                assert safe(F, T | I) and len(U) <= a+len(I)
            elif U:
                assert len(T) <= C-a and len(U) <= a
            cap = max(cap, len(T)+len(U))
    assert cap == C and all(counts)
    # If uncovered sites are left empty, the old maximum
    # plus a single such site is already an excess.
    empty = {x: (set() if x-100 in E else R) for x, R in rows.items()}
    bad = conflicts(install(old, empty, edges))
    assert safe(bad, (W-sources) | {100+min(E)})
    return counts


if __name__ == "__main__":
    print("exterior, spare only, reserved label used")
    print(check({0}, 2, {2: 8, 5: 8, 3: 9, 6: 9}, True))
    print(check({0, 2}, 1, {5: 8}))
