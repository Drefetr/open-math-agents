"""Local checks for CoreFibres. No Ramsey search."""
from itertools import combinations
from contact_tables import add, edge, triangle_free, subs
from return_joins import induced, colour
from heavy_wiring import graph
from exterior_rows import conflicts
from candidate_reset import safe


def core():
    g = graph(11, [])
    for i in range(5):
        edge(g, i, (i+1) % 5)
        for j in (-1, 1):
            edge(g, i+5, (i+j) % 5)
        edge(g, 10, i+5)
    assert triangle_free(g)
    assert all(colour(g, set(g)-{v}, 3) for v in g)
    return g


def check(F, l):
    # Hub 0, centres 1 and 2 with their own pentagon links.
    g = graph(3, [])
    fibres = [{add(g) for _ in range(l)} for v in F]
    X = set.union(*fibres)
    for x in X:
        edge(g, 0, x)
    for i in F:
        for j in F[i]:
            for x in fibres[i]:
                for y in fibres[j]:
                    edge(g, x, y)
    for i in (1, 2):
        ring = [add(g) for _ in range(5)]
        for x, y in zip(ring, ring[1:]+ring[:1]):
            edge(g, i, x)
            edge(g, x, y)
        edge(g, ring[0], min(fibres[10]))
    # A deletion of one point gives an order tie.
    deleted = add(g)
    edge(g, deleted, min(fibres[10]))
    W = set(g)-{0, 1, 2, deleted}
    h = induced(g, W)
    U = set.union(*fibres[5:10])
    V = set.union(*fibres[:5])
    copies = {(i, a): len(g)+2*i+a for i in (1, 2) for a in range(2)}
    for (i, a), v in copies.items():
        h[v] = set()
        for z in g[i] | (V if a else U):
            edge(h, v, z)
    for a in (0, 1):
        edge(h, copies[1, a], copies[2, 1-a])
    assert len(h) == len(g)
    for w in W:
        image = {x: x for x in h[w] & W}
        for (i, a), v in copies.items():
            if v in h[w]:
                image[v] = i if w in g[i] else 0
        assert set(image.values()) <= g[w]-{deleted}
        if w in U | fibres[10]:
            for x in h[w]-W:
                assert not h[x] & h[w]
        assert all(image[x] in g[image[y]] for x in h[w] for y in h[w] & h[x])
    old, new = conflicts(g), conflicts(h)
    assert all(e in new or any(f <= e for f in new) for e in old if e <= W)
    count = 0
    for J in subs(copies.values()):
        if not safe(J, new):
            continue
        P = {i for (i, a), v in copies.items() if v in J}
        if len(P) < len(J):
            P.add(0)
        assert len(P) == len(J)
        for e in old:
            if e & P and e <= W | P:
                assert not safe(J | (e & W), new)
                count += 1
    return len(W), count


if __name__ == "__main__":
    F = core()
    print("11 deletions passed. Exterior maps and clique checks:",
          [check(F, l) for l in (1, 2, 3)])
