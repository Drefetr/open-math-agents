"""Physical and factored tests for PairedGuards, standard library only."""
from itertools import product
from contact_tables import add, edge, rank, subs
from candidate_reset import compatible, safe
from exterior_rows import conflicts
from heavy_wiring import graph


def physical(mark, internal, packet):
    # W = D plus two extra neighbours. Owners and one tip are opened.
    D = set(range(7))
    W = set(range(9))
    H = graph(12, [(9, 0), (10, 1), (9, 7), (10, 8), (11, 5), (11, 6)])
    for i in range(2):
        if mark & (1 << i):
            edge(H, i, 7+i)
    if internal:
        edge(H, 5, 6)
    f = conflicts(H)
    c = max(len(R) for R in subs(H) if safe(R, f))
    rows = [{0, 7}, {1, 8}, {0, 1, 7, 8}]
    packs = [D-{3}] if packet else []
    q = graph(3, [(0, 1)])
    family = [R for R in subs(W) if safe(R, f)]
    clear = [R for R in family if compatible(H, D, R)]
    h = c-max(len(R)+sum(compatible(H, J, R) for J in packs) for R in clear)
    assert h >= 5
    for R in family:
        live = {i for i, J in enumerate(rows) if compatible(H, J, R)}
        assert len(R)+rank(q, live) <= c
        for J in packs:
            if compatible(H, J, R):
                assert R-{3} in clear
    G = {v: H[v] & W for v in W}
    lost = conflicts(G)-f

    def site(J):
        x = add(G)
        for v in J:
            edge(G, x, v)
        return x

    small = [site(J) for J in rows]
    edge(G, small[0], small[1])
    for x, J in zip(small, rows):
        edge(G, x, site(D-J))
    for J in packs+[D]*(h-3):
        site(J)
    bans = conflicts(G)
    assert len(G) == len(W)+len(packs)+h+3
    assert lost.isdisjoint(bans) and bool(lost) == bool(mark or internal)
    # Enumerate safe extensions directly using output forbidden sets.
    def search(R, i):
        if i == len(G):
            return len(R)
        top = search(R, i+1)
        T = R | {i}
        if safe(T, bans):
            top = max(top, search(T, i+1))
        return top

    actual = search(set(), 0)
    assert actual <= c
    return actual == c


def family(t):
    # In a block the first three sites see left, right and both.
    # A guard is available only if all exterior points lie in its small row.
    b, p, m = 5*t//4, 3*t, 3*t//2
    c = b+p
    block = graph(6, [(0, 1), (0, 3), (1, 4), (2, 5)])
    best = [0, 0, 0]
    for state in product(range(4), repeat=t):
        for u in (0, 1, b):  # all positive U counts give identical site constraints
            total = u+sum(state)
            plain = guarded = 0
            for i in range(0, t, 2):
                a, z = state[i:i+2]
                hits = (a, z, a+z)
                live = {j for j in range(3) if hits[j] == 0}
                plain += rank(block, live)
                live.update(j+3 for j in range(3) if hits[j] == total)
                guarded += rank(block, live)
            for j, (size, full) in enumerate(((plain, c-t), (guarded, p+t-m),
                                               (guarded, c-m))):
                best[j] = max(best[j], total+size+full*(total == 0))
    assert best == [c]*3
    base = c+b+t+p
    assert c+m+c-t == base-t//2
    assert c+m+p+t == base+t//4
    assert c+m+c == base+t//2


if __name__ == "__main__":
    results = [physical(*args) for args in product(range(4), range(2), range(2))]
    print(len(results), "physical installations passed, tight:", sum(results))
    family(4)
    print("Pentagon comparison passed for all leaf counts and U extremes")
