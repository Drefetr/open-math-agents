"""Small construction and probability checks for ConcentratedReplacement."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def subsets(s):
    for k in range(len(s)+1):
        for a in combinations(s, k):
            yield frozenset(a)


def edge(i, j):
    return frozenset((i, j))


def independent(s, edges):
    return not any(e <= s for e in edges)


def conflicts(v, edges):
    triangles = {s for s in subsets(v) if len(s) == 3 and
                 all(edge(*p) in edges for p in combinations(s, 2))}
    return triangles | {e for e in edges if not any(e <= s for s in triangles)}


def cover(v, edges):
    return min(len(a) for a in subsets(v) if all(e & a for e in edges))


def matching(edges):
    return max(len(a) for a in subsets(edges) if len(set().union(*a)) == 2*len(a))


def example():
    for h in range(3, 11):
        choices = {i: [int(i == j) for j in range(h)] for i in range(h)}
        for u in subsets(choices):
            free = sum(len({choices[i][j] for i in u}) < 2 for j in range(h))
            assert free == (h if len(u) <= 1 else h-len(u))
        constant = [[1]*h for i in range(h)]
        assert all(len(set(pair)) == 1 for pair in zip(*constant))


def check():
    t, x = frozenset(range(3)), frozenset(range(3, 6))
    f = {edge(0, 1), edge(1, 2)}
    a = {3: t, 4: t-{1, 2}, 5: t}
    base = {edge(3, 4)}
    old = base | {edge(0, 2)} | {edge(i, j) for i in x for j in a[i]}
    forbidden = conflicts(t | x, old)
    coins = [(i, min(p), max(p)) for i in x for p in f if p <= a[i]]
    results = []
    for bits in product((0, 1), repeat=len(coins)):
        prob = prod(Fraction(1+b, 3) for b in bits)
        k = {i: set(a[i]) for i in x}
        for (i, l, r), b in zip(coins, bits):
            k[i].discard((l, r)[b])
        contacts = {edge(i, j) for i in x for j in k[i]}
        out = conflicts(t | x, base | f | contacts)
        assert f <= out
        results.append((prob, contacts, out))
    assert sum(w for w, _, _ in results) == 1
    counts = Counter()
    for u in subsets(x):
        if not independent(u, forbidden):
            continue
        for j in subsets(t):
            if not independent(j, f):
                continue
            def passes(z, out):
                return not any(p <= u | {z} and z in p for p in out)
            marginal = [sum(w for w, _, out in results if passes(z, out)) for z in j]
            joint = sum(w for w, _, out in results if all(passes(z, out) for z in j))
            safe = sum(w for w, _, out in results if independent(u | j, out))
            assert safe <= joint == prod(marginal)
            if independent(u, base):
                assert safe == joint
            counts["strict"] += safe < joint
            local = {p for p in forbidden if p <= u | j}
            margin = cover(u | j, local)
            for _, contacts, out in results:
                if not independent(u | j, out) or not margin:
                    continue
                multi = [list(combinations(p & j, 2)) for p in local if len(p & j) >= 2]
                lost = {edge(z, i) for p in local if len(p & j) == 1
                        for z in p & j for i in p & u if edge(z, i) not in contacts}
                for pairs in product(*multi):
                    b = {edge(*pair) for pair in pairs}
                    for sub in subsets(j):
                        cost = len(j-sub) + cover(sub, {p for p in b if p <= sub})
                        count = matching({p for p in lost if p & sub})
                        assert cost + count >= margin
                        counts["internal"] += cost > len(j-sub)
                        counts["external"] += count > 0
                        counts["cases"] += 1
    for j in subsets(t):
        if not independent(j, f):
            continue
        family = [u for u in subsets(x) if len(u) == 2]
        def passes_all(z, events, out):
            return all(not any(p <= u | {z} and z in p for p in out) for u in events)
        def mass(events):
            return prod(sum(w for w, _, out in results if passes_all(z, events, out))
                        for z in j)
        exact = sum(w for w, _, out in results
                    if any(all(passes_all(z, [u], out) for z in j) for u in family))
        ie = sum((-1)**(len(events)+1)*mass(events) for events in subsets(family) if events)
        tree = sum(mass([u]) for u in family)-sum(mass([family[0], u]) for u in family[1:])
        assert exact == ie <= tree
    assert all(counts[k] for k in ("internal", "external", "strict"))
    print(dict(counts))


def internal():
    t = frozenset(range(5))
    v = t | {5}
    f = {edge(i, i+1) for i in range(4)}
    old = {edge(0, 2), edge(0, 3), edge(0, 4), edge(1, 4),
           edge(0, 5), edge(3, 5), edge(2, 5)}
    forbidden = conflicts(v, old)
    forced = {p for p in old if any(all(edge(i, z) in f for i in p) for z in t)}
    assert forced == {edge(0, 2)}
    q = [(a, b) for a, b in combinations(old-forced, 2) if a ^ b in f]
    candidates = [w for w in subsets(v) if independent(w, f)]
    expected = Counter()
    witnessed = 0
    for bits in product((0, 1), repeat=len(q)):
        kept = old-forced-{pair[b] for pair, b in zip(q, bits)}
        out = conflicts(v, kept | f)
        assert f <= out
        maximal = all(any(p in pair and set(pair) & kept for pair in q)
                      for p in old-forced-kept)
        for w in candidates:
            local = {p for p in forbidden if p <= w}
            lost = {p for p in old-kept if p <= w}
            if all(any(e <= p for e in lost) for p in local):
                expected[w] += Fraction(1, 2**len(q))
            if independent(w, out):
                margin = cover(w, local)
                assert 2*matching(lost) >= cover(w, lost) >= margin
                if maximal:
                    for p in lost:
                        assert any(all(edge(i, z) in kept | f for i in p)
                                   and any(edge(i, z) in f for i in p) for z in t-w)
                        witnessed += 1
    assert witnessed
    prob = {p: 0 if p in forced else Fraction(1, 2**sum(p in pair for pair in q))
            for p in old}
    for w in candidates:
        local = {p for p in forbidden if p <= w}
        assert expected[w] == sum((-1)**len(a)*prod(prob[e] for e in old
                                  if any(e <= p for p in a)) for a in subsets(local))
    print("Internal retention:", len(candidates), "candidates,", witnessed, "outside witnesses")


if __name__ == "__main__":
    internal()
    example()
    check()
