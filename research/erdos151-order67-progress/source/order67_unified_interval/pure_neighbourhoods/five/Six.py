"""Exact finite checks for Six.md. Python >= 3.9, no external dependencies."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement


def regular_case(missing):
    """Rule out the two possible local pictures in the 18-vertex Ramsey check."""
    anchors = range(1, 6)
    rest = range(6, 18)
    labels = [set(pair) for pair in combinations(anchors, 2) if pair not in missing]
    labels.extend({i} for pair in missing for i in pair)
    assert len(labels) == 12
    base = dict(zip(rest, labels))
    stars = {a: {0} | {v for v in rest if a in base[v]} for a in anchors}
    assert all(len(star) == 5 for star in stars.values())

    # Each candidate is a full neighbourhood of v, already checked against
    # the root and all five anchors. Adjacent vertices have no common neighbour.
    choices = {}
    for v in rest:
        pool = [u for u in rest if u != v and not (base[v] & base[u])]
        choices[v] = []
        for extra in combinations(pool, 5 - len(base[v])):
            star = base[v] | set(extra)
            if all(a in star or 1 <= len(star & stars[a]) <= 2 for a in anchors):
                choices[v].append(star)

    def search(domains):
        if not domains:
            raise AssertionError('regular case survived')
        v = min(domains, key=lambda u: len(domains[u]))
        nodes = 1
        for star in domains[v]:
            following = {}
            for u in domains:
                if u == v:
                    continue
                following[u] = [
                    other for other in domains[u]
                    if (u in star) == (v in other)
                    and (not (star & other) if u in star else 1 <= len(star & other) <= 2)
                ]
                if not following[u]:
                    break
            else:
                nodes += search(following)
        return nodes

    return search(choices)


RAMSEY = (0, 1, 3, 6, 9, 14, 18)


def remove(p, amount, ceiling=3):
    """Delete up to amount of the largest entries at most ceiling."""
    q = list(p)
    for j in range(ceiling, -1, -1):
        fixed = min(q[j], amount)
        q[j] -= fixed
        amount -= fixed
    return tuple(q)


def bonus(p):
    return sum(j * count for j, count in enumerate(p))


def residuals(q, k, t):
    """Worst residual histograms after deleting neighbours of a chosen root."""
    yield remove(q, k - 1)
    for top in combinations_with_replacement(range(4), k):
        if sum(top) >= t:
            continue
        tail = tuple(count - top.count(j) for j, count in enumerate(q))
        if min(tail) >= 0:
            yield remove(tail, 13 - k, top[0])


@lru_cache(None)
def force(p, k, t):
    """True certifies an independent k-set with bonus at least t, Delta <= 13."""
    if sum(p) < k or t > 3 * k:
        return False
    r = RAMSEY[k]
    if sum(p) >= r and bonus(remove(p, r - k)) - bonus(remove(p, r)) >= t:
        return True
    if k == 1:
        return False
    for w in range(3, -1, -1):
        if p[w]:
            q = list(p)
            q[w] -= 1
            if all(force(g, k - 1, t - w) for g in residuals(tuple(q), k, t)):
                return True
    return False


def pairs(m):
    return m * (m - 1) // 2


def packing(n, f):
    """Necessary tests in the absence of a qualifying six, from Six.md."""
    if n >= 37 and f >= 3:
        return False
    if n >= 34 and f >= 4:
        return False
    if n >= 21 and f >= 11:
        return False
    if n >= 24 and f >= 10:
        return False
    if n < 29 or f < 7:
        return True
    # Now 29 <= n <= 33, 7 <= f <= 9, and F is a matching plus isolates.
    # d counts F-to-P incidences and e counts F edges.
    for e in range(f // 2 + 1):
        for d in range(2 * e, 13 * f + 1):
            a, b = divmod(d - 2 * e, n - f)
            lower = (n - f - b) * pairs(a) + b * pairs(a + 1)
            upper = (36 - n) * (pairs(f) - e) - (f - 2) * (13 * f - d)
            if lower <= upper:
                return True
    return False


def verify():
    if not __debug__:
        raise RuntimeError('run without -O')
    print('Ramsey search nodes:', regular_case(((1, 2), (3, 4))),
          regular_case(((1, 2), (1, 3))))
    counts = [0, 0]
    for n in range(18, 44):
        for f in range(n + 1):
            allowed = packing(n, f)
            for c in range(n - f + 1):
                for b in range(n - f - c + 1):
                    p = (n - f - c - b, b, c, f)
                    if n + bonus(p) < max(67, n + 29):
                        continue
                    counts[0] += 1
                    if allowed:
                        counts[1] += 1
                        assert force(p, 6, 6), p
    print('Eligible histograms, after packing:', *counts)
    print('No exceptions to the six-root bound.')


if __name__ == '__main__':
    verify()
