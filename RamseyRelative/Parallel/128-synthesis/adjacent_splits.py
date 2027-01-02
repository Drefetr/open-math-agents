"""Check adjacent-pivot projection using the actual forbidden cliques."""
from itertools import combinations, product
from shared_relay_loss import edge, forbidden, induced, safe


def colour(g, V):
    bits = {}
    for z in V:
        if z in bits:
            continue
        bits[z] = 0
        stack = [z]
        while stack:
            x = stack.pop()
            for y in V & g[x]:
                if y not in bits:
                    bits[y] = 1-bits[x]
                    stack.append(y)
                elif bits[y] == bits[x]:
                    return None
    return bits


def split(g, P, Y):
    W = set(g)-P-Y
    assert safe(forbidden(g), P)
    h = induced(g, P | Y)
    images = {v: [v] for v in W}
    colours = {}
    for p in P:
        assert all(g[x] & g[p] for x in g[p]-Y)
        L = set()
        for x, z in combinations(g[p]-Y, 2):
            if z in g[x] and ({x, z} & P or g[x] & g[z] & W):
                L.update([x, z])
        c = colour(g, L)
        if c is None:
            return None
        colours[p] = c
        images[p] = [(p, 0), (p, 1)]
        edge(h, *images[p])
    for p, c in colours.items():
        for x in c:
            if x in W:
                edge(h, (p, c[x]), x)
            elif p < x:
                edge(h, (p, c[x]), (x, colours[x][p]))
    F = forbidden(h)
    for v in set(h)-W:
        assert all(frozenset([v, x]) in F for x in h[v])
    # Every preimage of every old forbidden set is forbidden.
    for e in forbidden(g):
        if not e & Y:
            for points in product(*(images[x] for x in e)):
                assert not safe(F, set(points))
    assert len(h) == len(g)+len(P)-len(Y)
    return h


def paths(n, k):
    A = set(range(n))
    Y = set(range(n, n+k))
    g = {}
    label = n+k
    for p in A:
        u, v = (p-1) % n, (p+1) % n
        a, b, w = range(label, label+3)
        label += 3
        edge(g, p, v)
        for x, z in [(u, a), (a, b), (b, v), (p, a), (p, b)]:
            edge(g, x, z)
        for x in [u, a, b, v]:
            edge(g, w, x)
        for y in Y:
            edge(g, p, y)
            edge(g, p, label)
            edge(g, y, label)
            label += 1
    for p in A:
        assert colour(g, g[p]-Y) is not None
    for P in [A, {0}, {0, 1}, set(range(0, n-1, 2))]:
        for y in Y:
            assert split(g, P, Y-{y}) is None
        assert split(g, P, Y) is not None
    assert len(split(g, A, Y)) > len(g)


def shared():
    g = {}
    edge(g, 0, 1)
    for x in range(2, 22):
        edge(g, x, 0)
        edge(g, x, 1)
    h = split(g, {0, 1}, set())
    assert sum(len(h[0, i] & {(1, 0), (1, 1)}) for i in range(2)) == 1
    # An unsupported odd link needs no exterior contacts.
    g = {}
    for x in range(5):
        edge(g, x, (x+1) % 5)
        edge(g, x, 5)
    assert colour(g, g[5]) is None
    assert len(split(g, {5}, set())[5, 0]) == 1


if __name__ == "__main__":
    shared()
    for n in [5, 7, 12]:
        paths(n, n//2+1)
    print("Adjacent splits: projection, shared tips, lost support and deletion checks passed.")
