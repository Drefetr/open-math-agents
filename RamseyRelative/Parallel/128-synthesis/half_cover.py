"""Exact finite checks for HalfCover. No external packages."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets


def cover_trials():
    rng = Random(151)
    v = set(range(8))
    edges = [p for p in subsets(v) if 1 <= len(p) <= 3]
    # One live deletion per scenario at most. Null scenarios allow
    # small atom probabilities in a tiny exhaustive ground set.
    full = [frozenset({i}) for i in v]+[frozenset()]*16
    count = 0
    for _ in range(36):
        bad = set(rng.sample(edges, rng.randint(1, 15)))
        w = [rng.randrange(10) for i in v]
        cost = lambda f: sum(w[i] for i in f)
        choices = sorted(subsets(v), key=cost)
        def opt(y):
            return next(f for f in choices if not f & y and
                        all(t & (f | y) for t in bad))
        tau = cost(opt(set()))
        rng.shuffle(full)
        for law in (full, full[:12], full[12:]):
            n = len(law)
            eta = Q(1, n)
            optima = [opt(y) for y in law]
            q = [Q(sum(i in f for f in optima), n) for i in v]
            mean = Q(sum(map(cost, optima)), n)
            for u in (Q(1, 5), Q(1, 3)):
                c = (1-3*eta-u)/2
                assert c > 0
                fixed = {i for i in v if q[i] >= c}
                live = {i for i in v if q[i] >= u}
                total = 0
                for y, f in zip(law, optima):
                    restored = f | fixed | (y & live)
                    assert all(t & restored for t in bad)
                    total += cost(restored)
                assert tau <= Q(total, n) <= (1/c+eta/u)*mean
                count += 1
    print("weighted restoration laws", count)


def rows():
    v = set(range(8))
    g = set(pairs({0, 1, 2})) | set(pairs({3, 4, 5})) | {e(6, 7)}
    original = conflicts(v, g)
    count = 0
    for z in (set(), {7}):
        h = v-z
        bad = conflicts(h, g)
        for y in ({2}, {1, 2}, {2, 5}):
            old = h-y
            for a, b in (({0, 3}, {4, 6}), ({0, 3, 4}, None)):
                assert safe(a, bad)
                left = {8, 9}
                right = {10, 11} if b else set()
                out = {p for p in g if p <= old}
                out |= {e(i, j) for i in left for j in a | right}
                if b:
                    out |= {e(i, j) for i in right for j in b}
                new = conflicts(old | left | right, out)
                if b:
                    assert sum(len(p) == 3 for p in new) < sum(
                        len(p) == 3 for p in original)
                for r in subsets(old | left | right):
                    if not safe(r, new) or not r & (left | right):
                        continue
                    assert safe(r & old, bad) and len(r-old) <= 2
                    if b:
                        assert not r & (a if r & left else b)
                    else:
                        assert not set(pairs(r & a)) & g
                    count += 1
    print("actual site selections", count)


def algebra():
    count = 0
    for k, s in ((1, 1), (5, 3), (11, 11), (101, 80)):
        for j in range(1, 50):
            z = Q(10+j, 20)
            x = z/(2*z-1)
            a, b = 2*s-1, k+s
            val = a*x+b*z
            assert 2*val-a-b >= 0
            assert (2*val-a-b)**2 >= 4*a*b
            count += 1
    print("exact denominator inequalities", count)


if __name__ == "__main__":
    cover_trials()
    rows()
    algebra()
