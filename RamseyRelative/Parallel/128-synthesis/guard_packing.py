"""Finite checks for GuardPacking.md. Run with assertions enabled."""
from itertools import combinations, permutations, product
from cut_rewiring import edge, safe, powers
from marked_depth import nb, marks


def palette():
    count = 0
    # Include unequal colour classes and isolated points.
    v = set(range(6))
    groups = [{0, 1, 2}, {3, 4}, {5}]
    col = {i: j for j, g in enumerate(groups) for i in g}
    for g in powers([edge(i, j) for i, j in combinations(v, 2) if col[i] != col[j]]):
        rings = [set().union(*(nb(g, i) for i in group)) for group in groups]
        total = 0
        for perm in permutations(range(3)):
            hit = {i for i in v if all(perm[col[i]] < perm[col[j]] for j in nb(g, i))}
            assert not any(e <= hit for e in g)
            total += len(hit) + sum(len(hit & ring) for ring in rings)
        assert total == 6*len(v)
        count += 1
    return count


def selectors():
    # Optimize over selectors after eliminating the path interiors.
    v = set(range(4))
    traces = [({i, j}, 0) for i, j in product(range(2), range(2, 4))]
    traces += [({i}, 1) for i in range(4)]
    for forbidden in powers(v):
        allowed = v-forbidden
        best = 0
        for counts in product(range(3), repeat=len(traces)):
            contacts = set(allowed)
            for (t, _), n in zip(traces, counts):
                if n:
                    contacts &= t
            loss = (sum(counts)**2-sum(n*n for n in counts))//2
            best = max(best, len(contacts)+sum(counts)-loss)
        assert len(v)-best == min([len(forbidden)] +
                                   [d+len(t & forbidden) for t, d in traces])


def reserve():
    # Neighbouring guards are disjoint. Contacts may be reused far away.
    sites = set(range(5))
    q = {edge(i, (i+1) % 5) for i in sites}
    old = {5, 6, 7, 8}
    base = {edge(i, j) for i, j in combinations([5, 6, 7], 2)}
    required = {5: {0}, 6: {0}, 7: set(), 8: {1, 3}}
    seen = set()
    for order in permutations(sites):
        minima = {i for i in sites if all(order.index(i) < order.index(j) for j in nb(q, i))}
        f = q | base
        for x, d in required.items():
            row = d | {i for i in minima if not nb(q, i) & d}
            assert d <= row and not any(e <= row for e in q)
            f.update(edge(x, i) for i in row)
            if x == 5:
                seen.update(row)
        assert not marks(sites | old, f) & q
        for u in safe(sites | old, f):
            assert not {0, 5, 6} <= u
            assert 8 not in u or not u & {1, 3}
    assert seen == {0, 2, 3}


if __name__ == '__main__':
    print('Colour-order identities:', palette())
    selectors()
    reserve()
    print('Selector prices and guard reuse passed')
