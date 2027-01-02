"""Small exact checks for the local growth and duplicate constructions."""
from fractions import Fraction
from itertools import combinations
from cut_rewiring import edge, maxima, powers


def growth():
    # Degree-one outsiders are independent. Every entrant displaces one point.
    n, p, h = 32, 3, 2
    # Use a degree bound of one in the finite drawing rule.
    assert p*2 <= n//2
    base = set(range(n))
    pool = set(range(n, 2*n))
    reps = []
    outcomes = []
    for draws in combinations(sorted(pool), p):
        old = base - {v-n for v in draws}
        extension = old | set(draws)
        assert all(len(extension & {v, v+n}) == 1 for v in base)
        outcomes.append(extension)
        if all(len(extension-s) > h for s in reps):
            reps.append(extension)
    assert 1 < len(reps) < len(outcomes)
    for rep in reps:
        count = sum(len(s-rep) <= h for s in outcomes)
        assert Fraction(count, len(outcomes)) <= 2**p * Fraction(2*p, n)**(p-h)
    assert all(any(len(s-rep) <= h for rep in reps) for s in outcomes)
    # Large symbolic instance with a nontrivial cardinality lower bound.
    c, n, p, t, h = 10**8, 10**14, 64, 100, 16
    w = p*t
    assert p*(c+1) <= n//2
    assert Fraction(n, 2*w)**(p-h) > (w+1)*2**p*c**2
    print('Local cover', len(outcomes), 'outcomes,', len(reps), 'representatives')


def duplicate():
    # Cycle and a bipartite example with repeated contact lists.
    examples = [(set(range(7)), {edge(i, (i+1) % 7) for i in range(7)}),
                (set(range(6)), {edge(i, j) for i in range(3) for j in range(3, 6)})]
    checks = 0
    for vertices, edges in examples:
        b = max(maxima(vertices, edges), key=len)
        outside = vertices-b
        links = {v: {u for u in b if edge(u, v) in edges} for v in outside}
        assert all(not links[x] & links[y] for x, y in combinations(outside, 2)
                   if edge(x, y) in edges)
        for omitted in powers(b):
            admitted = {v for v in outside if links[v] <= omitted}
            assert max(map(len, maxima(admitted, {e for e in edges if e <= admitted}))) <= len(omitted)
        for d in powers(b):
            for gap in range(1, len(d)+1):
                keep = {v for v in outside if len(links[v] & d) >= gap}
                if not keep:
                    continue
                top = b | {v+10 for v in d}
                new = {e for e in edges if e <= b | keep}
                new |= {edge(u+10, v) for v in keep for u in d & links[v]}
                high = [s for s in maxima(top | keep, new) if len(s) > len(top)-gap]
                assert high == [top]
                checks += 1
    assert checks
    print('Duplicate gap checks', checks)


if __name__ == '__main__':
    growth()
    duplicate()
