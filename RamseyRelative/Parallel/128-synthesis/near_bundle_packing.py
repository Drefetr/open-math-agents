"""Local checks for NearBundlePacking. No search over Ramsey orders."""
from itertools import combinations
from random import Random


def subsets(V):
    for k in range(len(V)+1):
        for T in combinations(V, k):
            yield set(T)


def edge(i, j):
    return frozenset((i, j))


def conflicts(V, E):
    triples = {frozenset(t) for t in combinations(V, 3)
               if all(edge(x, y) in E for x, y in combinations(t, 2))}
    return triples | {e for e in E if not any(e <= t for t in triples)}


def safe(S, F):
    return not any(f <= S for f in F)


def one_point(records):
    return not records or any(all(x in r for r in records) for x in records[0])


def local_control():
    m = 6
    U, V, Z = range(m), range(m, 2*m), range(2*m, 3*m)
    root = 3*m
    H = {edge(i, j) for i in U for j in V}
    H.update(edge(root, i) for i in range(2*m))
    H.update(edge(z, i) for z in Z for i in (z-m, z-2*m))
    E = {e for e in H if root not in e}
    old, new = conflicts(range(root+1), H), conflicts(range(root), E)
    pairs = [edge(i, i+m) for i in U]
    assert safe(set(range(2*m)), old) and not one_point(pairs)
    assert all(safe(q, new) for q in pairs)
    lost = set()
    for a, b in combinations(pairs, 2):
        crosses = {e for e in new-old if len(e) == 2 and e <= a | b}
        assert crosses and not (crosses & lost)
        lost.update(crosses)
    for S in subsets(range(2*m)):
        if safe(S, new):
            assert one_point([e for e in pairs if e <= S])
    assert len(lost) == m*(m-1)
    print("Original and intrinsic traces separated, lost supports:", len(lost))


def hall_checks(rng):
    # Each label has a star of pairs and a separate bare singleton.
    # Different labels can share some leaves and the singleton.
    count = positive = 0
    for _ in range(40):
        I, A, B = range(3), range(3, 6), range(6, 9)
        H = set()
        bundles = {}
        for i in I:
            star = [edge(i+3, j) for j in B if rng.randrange(2)]
            if not star:
                star.append(edge(i+3, 6))
            H.update(star)
            H.update(edge(i, x) for e in star for x in e)
            H.add(edge(i, 9))
            bundles[2*i] = star
            bundles[2*i+1] = [frozenset({9})]
        F = conflicts(range(10), H)
        c = max(len(S)+len(S.intersection(I)) for S in subsets(range(10)) if safe(S, F))
        for S in subsets(list(A)+list(B)+[9]):
            if not safe(S, F):
                continue
            live = {b for b, records in bundles.items() if any(e <= S for e in records)}
            deficit = c-len(S)
            for tickets in subsets(range(6)):
                names = {t//2 for t in tickets}
                N = {b for b in live if b//2 in names}
                assert len(N) >= len(tickets)-deficit
                count += 1
                positive += len(tickets) > deficit
    assert positive
    print("Ticket subset inequalities, positive right sides:", count, positive)


def forest(B, h, r, rng):
    # Each fresh oracle returns edges of a matching of size B-h+1.
    # Every offered edge shares the same physical triple in that query.
    # Reusing even two offered edges blindly would be invalid.
    goal = B-h+1
    old, paths = set(), []
    for _ in range(r):
        M = {}
        while len(M) < goal:
            inverse = {v: u for u, (v, _) in M.items()}
            parent = {i: None for i in range(B) if i not in M}
            visited = set()
            taken = old | {z for v, z in M.values()}
            while True:
                assert len(taken) <= (r+1)*B
                z = next(x for x in range((r+1)*B+1) if x not in taken)
                labels = rng.sample(range(B), goal)
                bundles = rng.sample(range(B), goal)
                choices = [(u, v) for u, v in zip(labels, bundles)
                           if u in parent and v not in visited]
                assert choices
                # Prefer extensions inside the matching before an augment.
                u, v = min(choices, key=lambda e: e[1] not in inverse)
                if v in inverse:
                    visited.add(v)
                    assert inverse[v] not in parent
                    parent[inverse[v]] = (u, v, z)
                    taken.add(z)
                    continue
                path = [(u, v, z)]
                while parent[u] is not None:
                    path.append(parent[u])
                    u = parent[u][0]
                paths.append(len(path))
                for u, v, z in path:
                    M[u] = (v, z)
                assert len(M) == len(inverse)+1
                assert len({v for v, z in M.values()}) == len(M)
                assert len({z for v, z in M.values()}-old) == len(M)
                break
        old.update(z for v, z in M.values())
    assert len(old) == goal*r
    return max(paths)


if __name__ == "__main__":
    rng = Random(151)
    local_control()
    hall_checks(rng)
    length = max(forest(b, h, 6, rng) for b in (7, 15, 29) for h in (1, 3, 6))
    assert length > 2
    print("Fresh witness augmentation, longest path in forward steps:", length)
