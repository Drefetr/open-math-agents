"""Physical controls for HubPlacement. No extremality assumed."""
from collections import defaultdict
from itertools import combinations
from random import Random

from contact_tables import subs
from exterior_rows import conflicts
from marked_vertex_returns import safe
from mixed_contact_trees import passes
from top_components import profiles, private, score
from triangle_kernel import unit, join


def install(H, rows, edges):
    g = defaultdict(set, {v: set(H[v]) for v in H})
    for i, R in rows.items():
        assert i not in H
        g[i] = set()
        for v in R:
            join(g, i, v)
    for i, j in edges:
        assert not rows[i] & rows[j]
        join(g, i, j)
    return g


def transport():
    rng = Random(151)
    checks = lifts = 0
    for width in (1, 2, 3):
        g = defaultdict(set)
        h, a, b = [unit(g, i, width) for i in range(3)]
        # Separate lower components whose tops are empty.
        private(g, a)
        private(g, b)
        X = {(20, b), (21, b)}
        Y = {(20, a), (21, a)}
        old = profiles(g)
        assert old[h] and old[a] and old[b]
        assert sum(t == old[h] for t in old.values()) == width
        for k in range(1, 10):
            W = set(g)-{h}
            W -= set(rng.sample(sorted(W-{a, b}-X-Y), k))
            H = {x: g[x] & W for x in W}
            before = profiles(H)
            # Exchange the private components. Repeated rows are permitted.
            rows = {i: ((H[a]-Y) | X if i % 2 else (H[b]-X) | Y)
                    for i in range(k+1)}
            edges = [(i, i+1) for i in range(k)]
            after = profiles(install(H, rows, edges))
            mapping = {frozenset(): frozenset()}
            for w in W:
                assert mapping.setdefault(old[w], after[w]) == after[w]
                assert before[w] == frozenset(e for e in after[w] if e <= W)
                lifts += len(after[w]-before[w])
                checks += 1
            for i in rows:
                assert after[i] == after[a if i % 2 else b]
            assert score(after) < score(old)
    assert lifts
    return checks, lifts


def selections():
    H = defaultdict(set)
    for i in range(5):
        join(H, i, (i+1) % 5)
        join(H, 5, i)
    for x, y in combinations([6, 7, 8], 2):
        join(H, x, y)
    H[9] = set()
    rows = {10: set(range(5)) | {7, 8}, 11: {9}, 12: set(range(5)),
            13: {7, 8}, 14: {9}}
    edges = [(10, 11), (11, 12), (12, 13), (13, 14), (14, 10)]
    g = install(H, rows, edges)
    old, new = conflicts(H), conflicts(g)
    assert old == {e for e in new if e <= H.keys()}
    n = good = 0
    for S in subs(g):
        T, U = S & H.keys(), S & rows.keys()
        predicted = (safe(old, T) and not any(i in U and j in U for i, j in edges)
                     and all(passes(H, rows[i], T) for i in U))
        assert safe(new, S) == predicted
        n += 1
        good += int(predicted and bool(U))
    return n, good


if __name__ == "__main__":
    print("profiles, lifted top edges", transport())
    print("selections, safe with sites", selections())
