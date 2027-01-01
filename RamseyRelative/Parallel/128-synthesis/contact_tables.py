"""Direct small controls for ContactTables.md. Standard library only."""
from fractions import Fraction
from random import Random
from deficit_routes import rank, subs


def edge(adj, x, y):
    adj[x].add(y)
    adj[y].add(x)


def add(adj):
    x = len(adj)
    adj[x] = set()
    return x


def triangle_free(adj):
    return all(not adj[x] & adj[y] for x in adj for y in adj[x])


def realize(d, D):
    adj = {v: set() for v in D}
    cap = max(d[s]+len(s) for s in d)
    f = {s: cap-d[s]-len(s) for s in d}
    assert all(f[s] >= f[t] for s in d for t in d if s <= t)

    def tree(a):
        nonlocal cap
        if len(a) <= 1:
            return
        x, y = add(adj), add(adj)
        edge(adj, x, y)
        cap += 1
        for z, part in [(x, a[::2]), (y, a[1::2])]:
            for point in part:
                edge(adj, point, z)
            tree(part)

    for j in range(1, f[frozenset()]+1):
        allowed = [s for s in f if f[s] >= j]
        candidates = []
        for s in allowed:
            if not any(s < t for t in allowed):
                v = add(adj)
                candidates.append(v)
                for u in D-s:
                    edge(adj, u, v)
        tree(candidates)
    assert triangle_free(adj)
    for s in d:
        assert rank(adj, set(adj)-(D-s), s) == cap-d[s]
    return adj, cap


def templates():
    rng = Random(151)
    for trial in range(48):
        D = set(range(3+trial % 2))
        q = {i: {(i-1) % 5, (i+1) % 5} for i in range(5)}
        independent = [i for i in subs(q) if all(not q[x] & i for x in i)]
        contacts = {v: rng.choice(independent) for v in D}
        d = {s: max(len(i)-sum(bool(contacts[v] & i) for v in s)
                    for i in independent) for s in subs(D)}
        adj, cap = realize(d, D)
        ids = {x: add(adj) for x in q}
        for x in q:
            for y in q[x]:
                edge(adj, ids[x], ids[y])
        for x in D:
            for y in contacts[x]:
                edge(adj, x, ids[y])
        assert triangle_free(adj)
        actual = max(rank(adj, set(adj)-(D-s), s) for s in d)
        predicted = max(cap-d[s]+rank(q, set(q)-set().union(*(contacts[v] for v in s)))
                        for s in d)
        assert actual == predicted == cap
        # For each positive entry, saturate the bound via the paying subtrace.
        for s in d:
            assert d[s] == max(rank(q, set(q)-set().union(*(contacts[v] for v in t)))
                               -len(s-t) for t in subs(s))
    print("48 realized site tables passed")


def profiles():
    rng = Random(79)
    D = set(range(4))
    for _ in range(30):
        patterns = [rng.choice(subs(D)) for _ in range(5)]
        f = {s: sum(s <= t for t in patterns) for s in subs(D)}
        cap = max(f[s]+len(s) for s in f)
        d = {s: cap-f[s]-len(s) for s in f}
        realize(d, D)
    print("30 additional tables passed")


def probability():
    for n in (2, 5, 7):
        q = {i: {(i-1) % n, (i+1) % n} for i in range(n)}
        b = n//2
        p = Fraction(1, 2*b)
        dist = {}
        for marked in subs(q):
            kept = frozenset(x for x in marked if not q[x] & marked)
            dist[kept] = dist.get(kept, 0)+p**len(marked)*(1-p)**(n-len(marked))
        assert sum(dist.values()) == 1
        for i in subs(q):
            if not i or any(q[x] & i for x in i):
                continue
            one = sum(w for a, w in dist.items() if a & i)
            two = sum(w*z for a, w in dist.items() for bset, z in dist.items()
                      if a & bset & i)
            assert one >= Fraction(len(i), 8*b)
            assert two >= Fraction(len(i), 32*b*b)
    print("exact singleton and triangle-pair probabilities passed")


if __name__ == "__main__":
    templates()
    profiles()
    probability()
