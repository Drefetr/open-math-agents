"""Finite checks of the stall payment. No Ramsey table."""
from itertools import combinations, product
from random import Random


def links(edges, vertices):
    adj = {x: set() for x in vertices}
    for x, y in edges:
        if x in adj and y in adj:
            adj[x].add(y)
            adj[y].add(x)
    return {frozenset((x,y)): adj[x] & adj[y] for x in adj for y in adj[x] if x < y}


def safe(T, graph):
    return all(L and not L & T for e, L in graph.items() if e <= T)


def rank(graph, vertices):
    for k in range(len(vertices), -1, -1):
        if any(safe(set(t), graph) for t in combinations(vertices, k)):
            return k


def example(p, direct):
    # Either one triangular blocker per pivot or two bare contacts per block.
    z = 4*p
    T, W, edges, blocks = set(), set(), [], []
    for i in range(p):
        u, v, x, y = range(4*i, 4*i+4)
        T.update([u, v])
        edges.extend([(u, v), (u, z), (v, z), (x, u)])
        if direct:
            blocks.append({x})
            edges.append((x, v))
        else:
            blocks.append({x, y})
            edges.extend([(y, v), (x, y)])
        W.update(blocks[-1])
    G = links(edges, W | T | {z})
    H = links(edges, T | {z})
    paid = links(edges, T)
    assert safe(T, H)
    assert all(not safe(T | {x}, G) for x in W)
    # Unique blocker(s) determine the witness. Every one needs z.
    for i, block in enumerate(blocks):
        X = set()
        for x in block:
            options = [e-{x} for e,L in G.items() if x in e and not L and e-{x} <= T]
            options += [e for e,L in G.items() if e <= T and x in L]
            assert len(options) == 1
            X.update(options[0])
        assert X == {4*i, 4*i+1}
        assert H[frozenset(X)] == {z} and not paid[frozenset(X)]
        assert bool(G[frozenset(X)] & W) == direct
    if p <= 3:
        assert rank(G, W | T | {z}) == 2*p+1
        assert rank(H, T | {z}) == 2*p
        assert rank(paid, T) == p


def cumulative():
    # Successive payments. Check permanent loss against every later safe subset
    # on the surviving endpoints. The intermediate traces need not be tops.
    rng = Random(151)
    runs = losses = 0
    for _ in range(80):
        A, B, Z = set(range(3)), set(range(3, 6)), set(range(6, 11))
        edges = list(product(A, B))
        edges += [(x, z) for x in A | B for z in Z if rng.random() < .55]
        current = links(edges, A | B | Z)
        charged = set()
        for z in rng.sample(sorted(Z), len(Z)):
            Z.remove(z)
            after = links(edges, A | B | Z)
            lost = {e for e,L in current.items() if e <= A | B and L and not after[e]}
            assert not lost & charged
            charged.update(lost)
            matching = set()
            for e in lost:
                if not any(e & f for f in matching):
                    matching.add(e)
            for bits in product((0,1), repeat=6):
                S = {i for i in A | B if bits[i]}
                if safe(S, after):
                    assert not any(e <= S for e in charged)
                    assert 6-len(S) >= len(matching)
            current = after
            runs += 1
            losses += len(lost)
    print("Physical payments and distinct permanently lost edges:", runs, losses)


if __name__ == "__main__":
    for p in (1, 2, 3, 256):
        for direct in (False, True):
            example(p, direct)
    cumulative()
    print("Direct and incidental stall controls passed.")
