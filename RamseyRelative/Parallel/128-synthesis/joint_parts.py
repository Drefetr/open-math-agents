"""Small direct tests of JointParts. No search for Ramsey numbers."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from contact_tables import add, edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from return_joins import induced


def cap(g, omit=frozenset()):
    bans = conflicts(g)

    @lru_cache(None)
    def best(S):
        active = [e for e in bans if e <= S]
        if not active:
            return len(S)
        v = Counter(x for e in active for x in e).most_common(1)[0][0]
        # Branch on excluding v or on hitting an active constraint at v.
        e = min((e for e in active if v in e), key=len)
        return max(best(S-{x}) for x in e)

    return best(frozenset(g)-omit)


def physical(stats):
    # Explicit 3-partite test at a=4, independent of the large-scale lemma.
    parts = [{0, 2, 9, 11}, {1, 3, 5, 7}, {4, 6, 8, 10}]
    edges = [(i, j) for i, j in combinations(range(12), 2)
             if (i-j) % 13 in {1, 5, 8, 12}]
    Q = graph(12, edges)
    assert triangle_free(Q) and cap(Q) == 4
    assert all(not Q[x] & B for B in parts for x in B)
    for k in (1, 2):
        X = set.union(*parts[:k])
        for marked, tips in product((False, True), (1, 2)):
            g = graph(12, [])
            private = [{12+i} for i in range(3-k)]
            for i in range(3-k):
                assert add(g) == 12+i
            # A common tip of every pair within each old group.
            for B in parts[:k]:
                T = [add(g) for _ in range(tips)]
                for v in T:
                    edge(g, v, add(g))
                for v, w in product(B, T):
                    edge(g, v, w)
                if marked and tips == 2:
                    edge(g, *T)
            if k == 2:
                x, y = next((x, y) for x, y in product(*parts[:2]) if y not in Q[x])
                z = add(g)
                edge(g, z, add(g))
                edge(g, x, z)
                edge(g, y, z)
                stats['forbidden cross pairs'] += 1
            # IDs outside X in the template have only been placeholders.
            K = induced(g, set(g)-set.union(*parts[k:]))
            c = cap(K)
            assert min(c-cap(K, X | P) for P in private) >= 4
            old_triangles = {e for e in conflicts(K) if len(e) == 3}
            for x, y in edges:
                edge(g, x, y)
            for B, P in zip(parts[k:], private):
                for x, y in product(B, P):
                    edge(g, x, y)
            assert {e for e in conflicts(g) if len(e) == 3} == old_triangles
            assert cap(g) <= c and len(g)-len(K) == 4*(3-k)
            stats['joint outputs'] += 1
            stats['marked inputs'] += bool(old_triangles)


def factored(stats):
    # (6) of SharedRamsey specialized to (3). With each core trace
    # fixed, check the exact slack for an arbitrary independent site set.
    a, p = 3, 2
    for x, i, j in product(range(a+1), repeat=3):
        loss = max(0, a-x-min(i, j))
        if not i or not j:
            assert loss >= a-x
        stats['trace counts'] += 1
    # Deleting domain points or entire banks of tips. In a bank still
    # present, a surviving group remains independent. Else charge a.
    for sizes in product(range(a+1), repeat=p+1):
        removed = (p+1)*a-sum(sizes)
        fixed = a if sum(sizes) >= 2*a-1 else p*a
        assert fixed-removed <= a
        for banks in subs(range(p+1)):
            bill = removed+a*len(banks)
            lower = max([sizes[i] for i in range(p+1) if i not in banks]+[0])
            for r in range(lower, sum(sizes)+1):
                # Empty private trace on min(r,a) independent old labels.
                loss = a-min(r, a)
                assert p*loss <= bill
                stats['separate bounds'] += 1


if __name__ == '__main__':
    stats = Counter()
    physical(stats)
    factored(stats)
    print(dict(stats))
