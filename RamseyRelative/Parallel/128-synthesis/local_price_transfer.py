"""Finite checks for LocalPriceTransfer, using frozen original conflicts."""
from collections import Counter
from itertools import combinations
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets
from recipient_swaps import blockers, extend

rng = Random(151)
stats = Counter()


def union(items):
    return frozenset().union(*items)


def price(r, y, f):
    return len(r)-len(extend(y, r, f))


def check(v, edges, banks, r, q, a, b):
    f = conflicts(v, edges)
    c = len(r)
    full = union(banks)
    ok = [s for s in subsets(full) if safe(s, f)]
    h = max(price(r, y, f)+len(extend(y, full-y, f))-c for y in ok)
    h = max(0, h)
    banks = [t-q for t in banks]
    x = full-q
    d = {ij for w in f if w <= x for ij in pairs(w)
         if not any(ij <= t for t in banks)}
    adj = {i: union(ij for ij in d if i in ij)-{i} for i in x}
    high = frozenset(i for i in x if len(adj[i]) > a)
    cand = [s for s in ok if s and len(s) <= b and s <= x-high]
    p, z = high, frozenset()
    for bank in banks:
        pins = [(t, rng.choice(sorted(w-{t}))) for t in bank & high
                for w in f if len(w) == 3 and t in w and not (w-{t}) & high
                and any(w-{t} <= j for j in banks if j != bank)]
        stats['designations'] += len(pins)

        def losses(y):
            req = (bank & y) | {t for t, i in pins if i in y}
            return next(l for l in subsets(bank)
                        if req <= l and safe((bank-l) | y, f))

        def restrict(l, u):
            return l & (u | union(adj[i] for i in u-bank))

        def separated(y, w):
            n = union(adj[i] for i in y)
            return not (y & w or n & w or (n-high) & union(adj[i] for i in w))

        groups = [[], []]
        for y in cand:
            if y & p:
                continue
            l = losses(y)
            assert len(l) <= a*len(y)
            rem = r-q-z
            if len(l) < len(y):
                kind = 0
            elif price(rem, y, f) > len(l):
                kind = 1
                cert = next(s for s in subsets(rem) if price(s, y, f) > len(l))
                assert len(cert) <= 2*(len(l)+1)
                z |= cert
            else:
                continue
            p |= y
            stats[['size violations', 'price violations'][kind]] += 1
            colours = groups[kind]
            for row in colours:
                if all(separated(y, w) for w, _ in row):
                    row.append((y, l))
                    break
            else:
                colours.append([(y, l)])
            assert len(colours) <= 1+b*a*a
        for kind, colours in enumerate(groups):
            for row in colours:
                y = union(w for w, _ in row)
                l = union(j for _, j in row)
                assert safe((bank-l) | y, f)
                if kind:
                    assert price(r, y, f) >= sum(len(j)+1 for _, j in row)
                assert len(row) <= c-len(bank)+kind*h

        tight = []
        for y in cand:
            if y & p:
                continue
            l = losses(y)
            labels = {i: rng.choice(bs) for i in r-q-z if (bs := blockers(i, y, f))}
            for u in subsets(y):
                lu = restrict(l, u)
                assert safe((bank-lu) | u, f)
                assert all(t in lu for t, i in pins if i in u)
                assert len(lu) >= max(len(u), price(r-q-z, u, f))
                assert len(lu) >= sum(w <= u for w in labels.values())
                stats['subset tests'] += 1
            stats['forced labels'] += len(labels)
            if len(l) == len(y) and 2*len(y) <= b:
                for w, j in tight:
                    if separated(y, w):
                        assert not l & j
                        assert safe((bank-l-j) | y | w, f)
                        stats['joint switches'] += int(not bank & (y | w))
                tight.append((y, l))
    assert len(p-high)+len(z) <= (b+2*a*b+2)*(1+b*a*a)*sum(
        2*(c-len(t))+h for t in banks)


def run():
    for m in (2, 5, 17):
        v = frozenset(range(2*m+1))
        edges = {e(0, i) for i in v-{0}} | {e(i, i+1) for i in range(1, 2*m, 2)}
        f = conflicts(v, edges)
        assert safe(v-{0}, f) and len(f) == m
        assert all(safe({0, i}, f) for i in v-{0})
        assert not safe({0, 1, 2}, f)
    for _ in range(220):
        v = frozenset(range(10))
        edges = set()
        for ij in pairs(v):
            if rng.random() < .4 and not any(
                    set(pairs(ij | kl)) <= edges | {ij}
                    for kl in edges if not ij & kl):
                edges.add(ij)
        f = conflicts(v, edges)
        r = extend(frozenset(), v, f)
        out = list(v-r)
        rng.shuffle(out)
        banks = []
        for i in out:
            for j, t in enumerate(banks):
                if rng.randrange(2) and safe(t | {i}, f):
                    banks[j] |= {i}
                    break
            else:
                banks.append(frozenset({i}))
        for a in (1, 3):
            q = frozenset(i for i in v if rng.random() < .06)
            check(v, edges, banks, r, q, a, 4)
    print(dict(stats))
    assert all(stats[s] for s in ('size violations', 'price violations',
                                  'forced labels', 'joint switches', 'designations'))


if __name__ == '__main__':
    run()
