"""Finite checks of RandomSiteEdges. No cap-specific search."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, log, exp
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets

rng = Random(151)


def probabilities():
    # Direct event frequencies on the exact conditional sample space.
    checks = 0
    for t, q in [(8, 2), (9, 3), (12, 4)]:
        labels = set(range(t))
        for _ in range(8):
            f = set(rng.sample(list(pairs(labels)), comb(t, 2)//(2*comb(q, 2))))
            overlap = {x for x in pairs(labels) if rng.random() < .13}
            delta = max(sum(v in x for x in overlap) for v in labels)
            choices = [set(x) for x in combinations(labels, q) if safe(set(x), f)]
            assert 2*len(choices) >= comb(t, q)
            for s in range(q, t+1):
                u = set(rng.sample(sorted(labels), s))
                d = rng.choice(choices)
                closed = d.union(*(x for x in overlap if x & d))
                small = [a for a in choices if a <= u]
                hit = sum(bool(a & closed) for a in small)
                assert Fraction(len(small), len(choices)) <= 2*Fraction(s, t)**q
                bound = Fraction(2*q*q*(1+delta), t)*Fraction(s, t)**(q-1)
                assert Fraction(hit, len(choices)) <= bound
                checks += 1
    # Check the local lemma inequalities in logs at the upper size scale.
    for power in (50, 80, 120):
        for q in (12, 20, 40):
            r0 = exp(power*(1-2/(q-2)))
            n = 1e-9*r0*r0/power**2
            p = 100*power/r0
            assert p < .5 and 2*p**3 < .5
            assert 12*n*p**3 + .001 < log(2)
            assert 2*n*p**3 + .001*p < p/8
            assert 2*power-p*r0/8 < -10*power
    return checks


def physical():
    success = mixed = residual = repeated = 0
    for _ in range(160):
        labels = set(range(5))
        w = set(range(5, 13))
        v = labels | w
        g = {x for x in pairs(v) if not x <= labels and rng.random() < .23}
        try:
            bad = conflicts(v, g)
        except AssertionError:
            continue
        ports = {i: {x for x in w if e(i, x) in g} for i in labels}
        owners = {x: {i for i in labels if x in ports[i]} for x in w}
        records = [(p, {x}) for x in w for p in pairs(owners[x])]
        for c in (g | bad):
            if not c <= w:
                continue
            for ask in product(*(owners[x] for x in sorted(c))):
                if len(set(ask)) < 2:
                    continue
                if c not in bad and not any(e(i, x) in bad for i, x in zip(ask, sorted(c))):
                    continue
                records.append((rng.choice(list(pairs(set(ask)))), c))
        rng.shuffle(records)
        used, f = set(), set()
        for p, c in records:
            if p not in f and not c & used:
                used.update(c)
                f.add(p)
        assert len(used) <= 3*len(f)
        remaining = w-used
        overlap = set().union(*(set(pairs(owners[x])) for x in remaining))
        assert overlap <= f
        residual += bool(overlap)
        for quota in (1, 2, 3):
            counts = {p: 0 for p in f}
            spent = set()
            for x in remaining:
                for p in pairs(owners[x]):
                    if counts[p] < quota:
                        spent.add(x)
                        counts[p] += 1
                        break
            left = set().union(*(set(pairs(owners[x])) for x in remaining-spent))
            assert all(counts[p] == quota for p in left)
            assert quota*len(left) <= len(spent)
            repeated += any(a > 1 for a in counts.values())
        requests = [d for d in subsets(labels) if d and safe(d, f)]
        for d in requests:
            row = set().union(*(ports[i] for i in d))-used
            assert safe(row, bad)
            for i in d:
                for x in row & ports[i]:
                    if e(i, x) in bad:
                        assert not any(e(x, y) in g for y in row-{x})
        cap = rank(v, bad)
        # Start with small random lists. Choose only eligible edges and
        # remove one user per Hall failure until the return rule holds.
        req = {i: rng.choice(requests) for i in range(20, 28)}
        eligible = [p for p in pairs(req) if not frozenset.intersection(*(req[i] for i in p))]
        site = set()
        rng.shuffle(eligible)
        for p in eligible:
            i, j = p
            if any(e(x, y) in overlap for x in req[i] for y in req[j]):
                continue
            if any(e(i, a) in site and e(j, a) in site for a in set(req)-p):
                continue
            site.add(p)
        for j in subsets(set(req)):
            if j <= set(req) and safe(j, site) and len(set().union(*(req[i] for i in j))) < len(j):
                req.pop(min(j))
        site = {p for p in site if p <= set(req)}
        rows = {i: set().union(*(ports[x] for x in d))-used for i, d in req.items()}
        assert all(not rows[i] & rows[j] for i, j in site)
        out = remaining | set(req)
        new = {c for c in g if c <= remaining} | site | {
            e(i, y) for i in rows for y in rows[i]}
        outbad = conflicts(out, new)
        assert site <= outbad and rank(out, outbad) <= cap
        assert all(len(j) <= len(set().union(*(req[i] for i in j)))
                   for j in subsets(set(req)) if safe(j, site))
        success += 1
        mixed += any(len(c) == 3 for c in bad)
    assert mixed and residual and repeated
    return success, mixed, residual, repeated


if __name__ == "__main__":
    print("probability checks:", probabilities())
    print("hosts, mixed, surviving overlaps, repeated uses:", physical())
