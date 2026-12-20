"""Independent finite replay of TripleBound from EightTrial.lean.

The input is the shape proved in Eight.Trial.root. No graph files, solver
or generated rows are used. This program does not produce a Lean proof.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def independent(rows):
    return [s for s in range(1 << len(rows))
            if all(not (s >> i & 1 and s & row) for i, row in enumerate(rows))]


def graph(n, edges):
    rows = [0] * n
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def bases():
    # Root 7 has neighbours 5 and 6. Its five non-neighbours are
    # 2-regular. Check every labelling and quotient only by permutations.
    pairs = list(combinations(range(5), 2))
    regular = set()
    for bits in range(1 << len(pairs)):
        g = graph(5, [e for k, e in enumerate(pairs) if bits >> k & 1])
        if all(row.bit_count() == 2 for row in g):
            regular.add(g)
    cycle = [(i, (i+1) % 5) for i in range(5)]
    base = graph(5, cycle)
    labellings = {p: graph(5, [(p[i], p[j]) for i, j in cycle])
                  for p in permutations(range(5))}
    assert regular == set(labellings.values())
    sym = [p for p, g in labellings.items() if g == base]
    for masks in combinations_with_replacement(independent(base), 2):
        # Neighbours 5 and 6 cannot be adjacent. Each mask is independent
        # by triangle-freeness. Sort them up to exchange of those labels.
        if any(tuple(sorted(sum(1 << p[i] for i in range(5) if m >> i & 1)
                            for m in masks)) < masks for p in sym):
            continue
        cross = [(j, i) for j, mask in enumerate(masks, 5) for i in range(5)
                 if mask >> i & 1]
        rows = graph(8, cycle + [(7, 5), (7, 6)] + cross)
        if all(s.bit_count() <= 3 for s in independent(rows)):
            yield rows


def subsets(triple):
    for c in range(1, 8):
        hits = 0
        for i, mask in enumerate(triple):
            if c >> i & 1:
                hits |= mask
        yield c, hits


def check(rows):
    ind = independent(rows)
    e = sum(m.bit_count() for m in rows) // 2
    # alpha[s] is the largest independent set avoiding all bits of s.
    alpha = [max(x.bit_count() for x in ind if not x & s) for s in range(256)]
    marks = [x for x in ind if x.bit_count() == 2]
    triples = [t for t in combinations_with_replacement(ind, 3)
               if all(x.bit_count() + sum(not x & m for m in t) <= 4 for x in ind)]
    # Subsets of a triple refer to indices, even when some masks coincide.
    parts = {t: list(subsets(t)) for t in triples}
    outcomes = Counter()
    for a, b in combinations_with_replacement(triples, 2):
        possible = sum(1 << k for k, (u, v) in enumerate(product(a, b)) if not u & v)
        tests = []
        # Empty sides demand nothing by the individual alpha-four tests.
        for (c, left), (f, right) in product(parts[a], parts[b]):
            size = c.bit_count() + f.bit_count()
            hits = left | right
            if size + alpha[hits] < 5:
                continue
            options = possible & sum(1 << (3*i+j) for i in range(3) if c >> i & 1
                                     for j in range(3) if f >> j & 1)
            tests.append((size, hits, options))
        for p in marks:
            forced = 0
            for size, hits, options in tests:
                if size + alpha[hits] >= 6 or size + alpha[hits | p] >= 5:
                    if not options:
                        break
                    if options.bit_count() == 1:
                        forced |= options
            else:
                degree_sum = sum(m.bit_count() for m in a+b)
                price = e + degree_sum + forced.bit_count()
                assert price >= 30, (rows, a, b, p, price)
                outcomes[price] += 1
    return e, len(triples), len(marks), dict(outcomes)


if __name__ == "__main__":
    results = sorted(map(check, bases()))
    assert results == [(10, 48, 18, {30: 4}), (11, 25, 17, {})]
    for e, triples, marks, costs in results:
        print(f"{e} edges, {triples} triples, {marks} pairs, compatible by cost {costs}")
