"""Checks for LightLinks.md. Standard library, no Ramsey number search."""
from itertools import combinations
from random import Random
from exterior_rows import conflicts, edge, subs, add


def check(g, D, X, b, p, exact=False):
    F = set(g)-{d for d in D if not g[d] & D}
    n = lambda S: set().union(*(g[v] for v in S))
    Z = {z for z in F if len(g[z] & D) > b}
    A = (n(X) & F)-X-Z
    D0 = {d for d in D if len(g[d] & A) >= b}
    W = sum(min(b, len(g[d] & A)) for d in D)
    assert not X & (D | Z)
    zero = {z for z in A if not (g[z] & (D-D0))}
    pairs = [(x, y) for x, y in combinations(X, 2) if y in g[x]]
    if exact:
        assert b == p//4 and 3*len(X)+len(pairs) <= b
        assert 16*len(X)*W <= b*b
    packets = [{x} for x in X]+[zero & g[x] for x in X]
    packets += [zero & g[x] & g[y] for x, y in pairs]
    positive = A-zero
    for x in X:
        part = positive & g[x]
        positive -= part
        m = len(part)
        colors = []
        while part:
            v = max(part, key=lambda z: len(g[z] & part))
            if len(g[v] & part)**2 < m:
                break
            colors.append(g[v] & part)
            part -= colors[-1]
        while part:
            color = set()
            for z in part:
                if not color & g[z]:
                    color.add(z)
            colors.append(color)
            part -= color
        for color in colors:
            packet = set()
            weight = 0
            for z in color:
                cost = len(g[z] & (D-D0))
                if weight+cost > b:
                    packets.append(packet)
                    packet, weight = set(), 0
                packet.add(z)
                weight += cost
            packets.append(packet)
    packets = [e for e in packets if e]
    r = len(packets)
    loss = max(len(n(e) & D) for e in packets)
    if exact:
        assert r <= 2*b and loss <= 2*b
    if r+loss > p:
        return None
    old = conflicts(g)
    good = [s for s in subs(g) if not any(a <= s for a in old)]
    clear = [s for s in good if s <= F and not n(s & D) & s & D]
    c = max(max(map(len, good)), p+max(map(len, clear)))
    h = {v: g[v].copy() for v in g}
    for e in packets+[set()]*(p+1-r):
        i = add(h)
        for z in e | (D-n(e)):
            edge(h, z, i)
    sites = set(h)-set(g)
    bans = conflicts(h)
    assert {a for a in bans if not a & sites} == old
    assert all(len(a & sites) <= 1 for a in bans)
    excesses = 0
    for s in good:
        disabled = {i for a in bans if a-sites <= s for i in a & sites}
        if len(s)+len(sites)-len(disabled) <= c:
            continue
        excesses += 1
        assert not disabled and s in clear and not s & X and len(s) == c-p
        for B in subs(X):
            matched = s & Z & n(B)
            for use in good:
                if use <= B:
                    assert (s-matched) | use in clear
                    assert len(use) <= len(matched)
    return (excesses, bool(D0), bool(pairs), bool(Z), bool(zero), bool(A-zero), bool(n(D) & D))


def shores(m, p):
    g = {0: set()}
    def tree(V):
        if len(V) == 1:
            return
        x, y = add(g), add(g)
        edge(g, x, y)
        for u, part in [(x, V[::2]), (y, V[1::2])]:
            for v in part:
                edge(g, u, v)
            tree(part)
    D, sides = [], []
    for _ in range(2):
        side = [add(g) for i in range(m)]
        sides.append(set(side))
        tree(side)
        for v in side:
            edge(g, 0, v)
            D.append(add(g))
            edge(g, v, D[-1])
    for d in D[p:]:
        edge(g, d, add(g))
    f = conflicts(g)
    maxima = set()
    cap = empty = 0
    for s in subs(g):
        if any(a <= s for a in f):
            continue
        cap = max(cap, len(s))
        if not s & set(D):
            empty = max(empty, len(s))
            if len(s) == 4*m-p and 0 not in s:
                maxima.add(s & (sides[0] | sides[1]))
    assert cap == 4*m and empty == cap-p
    assert all(frozenset([x, y]) in maxima for x in sides[0] for y in sides[1])


def main():
    rng = Random(151)
    checks = []
    for i in range(240):
        g = {x: set() for x in range(8)}
        D = set(range(3))
        X = set(range(3, 4+i%2))
        b = 1+i%3
        for u, v in combinations(g, 2):
            both = g[u] & g[v]
            if ({u, v} <= D and (i%2 or v-u > 1)) or rng.random() > .44 or any(g[z] & both for z in both):
                continue
            if u in D and v in X and len(g[v] & D) >= b:
                continue
            edge(g, u, v)
        if any(row <= D for row in conflicts(g)):
            continue
        res = check(g, D, X, b, 7)
        if res:
            checks.append(res)
    totals = list(map(sum, zip(*checks)))
    assert len(checks) >= 100 and all(totals)
    print(len(checks), "direct budget tests, counts", totals)
    # Exact scale, including an edge with a zero-weight common neighbour.
    g = {i: set() for i in range(6)}
    for i, j in [(1, 2), (2, 3), (3, 1), (1, 4), (4, 0), (2, 5)]:
        edge(g, i, j)
    assert check(g, {0}, {1, 2}, 7, 28, True)[0] == 0
    shores(2, 1)
    print("exact budget and two-shore test passed")


if __name__ == "__main__":
    main()
