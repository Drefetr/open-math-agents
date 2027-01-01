"""Direct tests of AnchorFibres.md, standard library only."""
from itertools import combinations, permutations
from math import comb
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets


def nbr(x, edges):
    return set().union(*(a-{x} for a in edges if x in a))


def attach(h, g, q, template, f):
    p = set(f)
    z = {i: 20+i for i in p}
    assert all(a not in g for a in pairs(p))
    for i, j in pairs(p):
        if nbr(i, g) & nbr(j, g):
            assert f[i] != f[j] and e(f[i], f[j]) not in template
    links = {e(i, f[i]) for i in p}
    out = g | template | links
    for i in p:
        row = nbr(i, g) | nbr(f[i], template) | {j for j in p-{i} if f[j] == f[i]}
        out.update(e(z[i], x) for x in row)
    out.update(e(z[i], z[j]) for i, j in pairs(p)
               if f[i] != f[j] and e(f[i], f[j]) in template)
    v = h | q | set(z.values())
    old, bad = conflicts(h, g), conflicts(v, out)
    expected = {t for t in old if len(t) == 3}
    for i in p:
        expected.update(a | {z[i]} for a in pairs(nbr(i, g)) if a in g)
    assert expected == {t for t in bad if len(t) == 3}
    assert links <= bad and template <= bad and old <= bad
    assert rank(v, bad) <= rank(h, old) + rank(q, template)
    return v, bad


def duplicate(h, g, p, b):
    out = g.copy()
    dep = {i: {j for j in p-{i} if nbr(i, g) & nbr(j, g)} for i in p}
    for i in b:
        out.update(e(20+i, j) for j in nbr(i, g) | (p-{i}-dep[i]))
    old = conflicts(h, g)
    v = h | {20+i for i in b}
    val = max(len(t) + sum((t & p)-{i} <= dep[i] for i in b & t)
              for t in subsets(h) if safe(t, old))
    assert val == rank(v, conflicts(v, out))
    return val


def veto(h, g, p):
    bad = conflicts(h, g)
    c = rank(h, bad)
    dep = {a for a in pairs(p) if set.intersection(*(nbr(i, g) for i in a))}
    tops = [t for t in subsets(h) if len(t) == c and safe(t, bad)]
    for labels in subsets(p):
        if not labels or not safe(labels, dep):
            continue
        family = [t for t in tops if any(
            all(e(i, j) in dep for j in (p & t)-{i}) for i in labels & t)]
        y = min((s for s in subsets(h) if all(s & t for t in family)), key=len)
        kept = h - (y-labels)
        assert duplicate(kept, {a for a in g if a <= kept}, p & kept, labels-y) <= c
        assert len(kept) + len(labels-y) == len(h) + len(labels) - len(y)


def balanced():
    for sizes in ((3, 2), (2, 2, 2), (2, 2, 1, 1), (1, 1, 0)):
        slots = [j for j, t in enumerate(sizes) for _ in range(t)]
        n = len(slots)
        coeff = [1] + [0]*n
        for t in sizes:
            for i in range(n, 0, -1):
                coeff[i] += t*coeff[i-1]
        counts = [0]*(n+1)
        orders = list(permutations(slots))
        for order in orders:
            for i in range(n+1):
                counts[i] += len(set(order[:i])) == i
        assert all(counts[i]*comb(n, i) == coeff[i]*len(orders) for i in range(n+1))
    print("Balanced slot probabilities passed")


def random_cases():
    rng = Random(151)
    h = set(range(7))
    q = set(range(10, 14))
    template = {e(10, 11), e(11, 12), e(12, 13)}
    total = repeated = adjacent = overlaps = 0
    for _ in range(180):
        g = {a for a in pairs(h) if rng.random() < .32}
        if any(all(a in g for a in pairs(s)) for s in combinations(h, 4)):
            continue
        p = rng.choice([s for s in subsets(h) if len(s) >= 3 and safe(s, g)])
        f = {}
        for i in p:
            possible = [x for x in q if all(not (nbr(i, g) & nbr(j, g)) or
                      (x != f[j] and e(x, f[j]) not in template) for j in f)]
            if possible:
                f[i] = rng.choice(possible)
        attach(h, g, q, template, f)
        duplicate(h, g, p, p)
        duplicate(h, g, p, rng.choice(subsets(p)))
        veto(h, g, p)
        repeated += len(set(f.values())) < len(f)
        adjacent += any(a <= set(f.values()) for a in template)
        overlaps += any(nbr(i, g) & nbr(j, g) for i, j in pairs(f))
        total += 1
    assert min(repeated, adjacent, overlaps) > 0
    print(total, "hosts,", repeated, "repeated anchors,", adjacent,
          "adjacent images,", overlaps, "overlapping neighbourhoods")


def controls():
    # Odd wheel and a disjoint edge in the same fibre.
    h = set(range(8))
    g = {e(i, (i+1) % 5) for i in range(5)} | {e(5, i) for i in range(5)} | {e(6, 7)}
    attach(h, g, {10, 11}, {e(10, 11)}, {5: 10, 6: 10})
    for p in (7, 8):
        h = set(range(2*p))
        primaries = set(range(p))
        g = {e(i, i+p) for i in primaries}
        duplicate(h, g, primaries, primaries)
        g.update(e(i+p, (i+1) % p+p) for i in primaries)
        assert rank(h, conflicts(h, g)) == p
        v, bad = attach(h, g, {17, 18}, {e(17, 18)}, {i: 17 for i in primaries})
        assert rank(v, bad) == p+1
        # Compare with the previous paired cycle using the same order.
        cyc = g | {e(i, 20+i) for i in primaries} | {
            e(20+i, p+(i+1) % p) for i in primaries}
        w = h | {20+i for i in primaries}
        assert rank(w, conflicts(w, cyc)) >= p+2
    print("Odd wheel, separated matching and cycle controls passed")


if __name__ == "__main__":
    balanced()
    random_cases()
    controls()
