"""Check local incidence, tip histories and finite fan losses without Ramsey data."""
from itertools import combinations, product
from random import Random


def graph(edges):
    N = {}
    for x, y in edges:
        N.setdefault(x, set()).add(y)
        N.setdefault(y, set()).add(x)
    return N


def count(N, H, d):
    # Count ordered pairs including x=y, once per common spine.
    C = max(map(len, N.values()))
    pairs = {(x, y): len(N[x] & N[y]) for x, y in product(N, repeat=2)}
    by_tips = sum(sum(u < v and v in N[u] for u, v in product(N[x] & N[y], repeat=2))
                  for (x, y), m in pairs.items() if m <= H)
    by_edges = bad = 0
    for u, v in combinations(N, 2):
        if v not in N[u]:
            continue
        A = N[u] & N[v]
        for x in A:
            low = sum(pairs[x, y] <= H for y in A)
            by_edges += low
            bad += len(A) >= d and 2*low > len(A)
    assert by_tips == by_edges
    assert bad*d <= 2*by_edges <= H*len(N)*C*C


def dense(b, s):
    edges, W = [], set()
    for i in range(b):
        A, B, D = [range(s*(3*i+j), s*(3*i+j+1)) for j in range(3)]
        W.add(A[0])
        for U, V in combinations([A, B, D], 2):
            edges.extend(product(U, V))
    N = graph(edges)
    old = weak = 0
    for x in W:
        for u, v in combinations(N[x], 2):
            if v in N[u]:
                old += 1
                for z in (N[u] & N[v])-W:
                    weak += len(N[x] & N[z]) < 2*s
    assert old == b*s*s and weak == 0


def switch(b, s):
    z = -1
    edges, blocks, gone, T = [], [], set(), set()
    for i in range(b):
        u = i*(2*s+2)
        v = u+1
        A = set(range(u+2, u+2+s))
        leaves = set(range(u+2+s, u+2+2*s))
        x = min(A)
        blocks.append((x, u, v))
        T.update((u, v))
        gone.update(A-{x})
        edges.extend(product(A, leaves | {u, v}))
        edges.extend([(u, v), (u, z), (v, z)])
    N = graph(edges)
    W = {x for x, _, _ in blocks}
    for x, u, v in blocks:
        tips = N[u] & N[v]
        assert tips-W-gone == {z}
        assert len(N[x] & N[z]) == 2
        assert len(tips & gone) == s-1
        assert all(len(N[x] & N[y]) == s+2 for y in tips-{z})
        assert N[u] & T == {v} and N[v] & T == {u}
    assert len(T) == 2*b


def discards():
    rng = Random(151)
    for _ in range(500):
        q = rng.randint(2, 10)
        a = rng.randint(1, 4)
        b = 64*a*a*q*rng.randint(1, 5)
        f = b//(64*a*a*q)
        # Start with the minimum direct count after exceptional losses.
        m = rng.randint(b//16, b//8)
        assigned = [0]*rng.randint(1, a*a*(q-1))
        for _ in range(m):
            assigned[rng.randrange(len(assigned))] += 1
        weak = [max(0, t-f) for t in assigned]
        assert sum(t for t in weak if t >= f) >= b//32


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(100):
        N = graph((x, y) for x, y in combinations(range(21), 2)
                  if x % 3 != y % 3 and rng.random() < .55)
        for H in (2, 4, 8):
            count(N, H, 3)
    for s in (2, 5, 11):
        dense(128, s)
        switch(128, s)
    discards()
    print("300 ordered-pair counts, 500 fan loss tests and both tip controls passed.")
