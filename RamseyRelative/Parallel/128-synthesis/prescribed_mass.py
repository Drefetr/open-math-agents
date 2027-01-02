"""Local finite tests. Disjoint triangle controls use the valid profile 2j."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random
from shared_diamond_payments import forbidden, safe


def profile(i):
    return 2*i


def count(u, f, h):
    tail = sum((F(profile(i), i*(i+1)) for i in range(1, f)), F())
    return (F(u, h) + min(u, profile(2*h-1))*(F(1, f)-F(1, h)) + tail)


def potential():
    for f, h in ((1, 1), (3, 3), (2, 5), (5, 12)):
        for u in range(1, 100):
            v, bill = u, 0
            while v:
                if h > f and v > profile(2*h-1):
                    v -= h
                else:
                    v -= min(f, (v+1)//2)
                bill += 1
            assert bill <= count(u, f, h)
    for h in range(1, 40):
        for j in range(h//2+1):
            assert F(comb(2*h-j, h), comb(2*h, h)) >= F(1, 3**j)


def checks():
    # Intrinsic witnesses are recomputed for each induced sample.
    n, d, r, D, L, f = 48, 3, 4, 40, 20, 4
    m = profile(r-1)
    assert L-f*d > m and r*count(m, f, f) <= D-L
    v = set(range(n))
    edges = {frozenset(e) for i in range(0, n, 3)
             for e in combinations(range(i, i+3), 2)}
    fs = forbidden(v, edges)

    def take(pool, s):
        if not s:
            return set()
        # Take at most one from a residual bare pair.
        picked = set()
        for i in range(0, n, 3):
            group = sorted(pool & set(range(i, i+3)))
            picked.update(group[:min((len(group)+1)//2, s-len(picked))])
        assert len(picked) == s
        assert safe(picked, forbidden(pool, edges & {e for e in edges if e <= pool}))
        return picked

    def serve(score, box):
        order = sorted(v, key=score.get, reverse=True)
        center = F() if box else F(sum(score[i] for i in order[:D]), D)
        shifted = {i: score[i]-center for i in v}
        reserve = set(order[:L])
        positive = {i for i in v if shifted[i] > 0}
        if not box and sum(a >= 0 for a in shifted.values()) > m:
            result = take({i for i in v if shifted[i] >= 0}, r)
        else:
            groups = []
            remaining = positive.copy()
            while remaining:
                j = take(remaining, min(f, (len(remaining)+1)//2))
                groups.append(j)
                remaining -= j
            assert len(groups) <= count(len(positive), f, f)
            best = max(groups, key=lambda j: sum(shifted[i] for i in j),
                       default=set())
            free = {i for i in reserve if all(i//3 != x//3 for x in best)}
            assert len(free) > m
            result = best | take(free, r-len(best))
        assert len(result) == r and safe(result, fs)
        positive_sum = sum(max(z, 0) for z in score.values())
        negative_sum = sum(max(-z, 0) for z in score.values())
        lower = (positive_sum/count(n, f, f)-negative_sum*F(r, n-L)
                 if box else r*center)
        assert sum(score[i] for i in result) >= lower

    rng = Random(151)
    for j in range(70):
        score = {i: rng.randrange(-50, 50) for i in v}
        if j % 2:
            for i in rng.sample(sorted(v), 1+j % m):
                score[i] += 10000
        serve(score, True)
        serve(score, False)
    for z in (-3, 0, 7):
        for box in (True, False):
            serve(dict.fromkeys(v, z), box)

    # Commit two disjoint sets with r/n each, then explicitly realize
    # the residual law on the other 40 points by cyclic offsets.
    committed = [{i+offset for i in (0, 3, 6, 9)} for offset in (0, 1)]
    left = sorted(v-set.union(*committed))
    beta = len(committed)*F(r, n)
    assert len(left) == D and (1-beta)*F(r, D) == F(r, n)
    law = [(j, F(r, n)) for j in committed]
    for i in range(D):
        law.append(({left[(i+10*a) % D] for a in range(r)}, (1-beta)/D))
    assert all(len(j) == r and safe(j, fs) for j, _ in law)
    assert sum(p for _, p in law) == 1
    assert all(sum(p for j, p in law if i in j) == F(r, n) for i in v)
    contacts = {i: {i % 4, i % 3} for i in v}

    def span(j):
        return len(set.union(*(contacts[i] for i in j)))

    price = min(span(j) for j, _ in law)
    collisions = sum(F(r, n)*(sum(len(contacts[i]) for i in j)-span(j))
                     for j in committed)
    assert collisions > 0
    assert F(r, n)*sum(map(len, contacts.values())) >= price+collisions


if __name__ == "__main__":
    potential()
    checks()
    print("PrescribedMass passed: potential, sampling, signed scores and fixed sets")
