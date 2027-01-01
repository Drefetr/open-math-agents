"""Finite regressions for OmissionSchedule. No LP solver required."""
from itertools import combinations
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets, rank

rng = Random(151)


def independent(a, g):
    return not any(edge <= a for edge in g)


def maxima(v, g):
    bad = conflicts(v, g)
    c = rank(v, bad)
    return [frozenset(a) for a in combinations(v, c) if safe(set(a), bad)]


def response(a, g, tops):
    isolates = a - set().union(*(p for p in g if p <= a))
    return next((f for f in tops if not f & isolates and independent(f & a, g)), None)


def schedule():
    # A triangle and a bare pentagon. The first response is universal
    # but marked deletion can fail. All costs scaled by six.
    v = set(range(8))
    g = set(pairs({0, 1, 2})) | {e(3+i, 3+(i+1)%5) for i in range(5)}
    bad = conflicts(v, g)
    tops = maxima(v, g)
    for a in subsets(v):
        if safe(a, bad):
            assert response(a, g, tops) is not None
    lag = [0]*len(v)
    profiles = [[2]*len(v)]
    for i in range(3):
        profiles.append([3*int(j != i) for j in v])
    for i in range(240):
        a = {x for x in v if lag[x] > 0}
        assert safe(a, bad)
        rng.shuffle(tops)
        f = response(a, g, tops)
        s = response(a & f, g, tops)
        assert not f & s & a
        q = profiles[0] if i < 60 else rng.choice(profiles)
        assert all(sum(q[x] for x in p) <= 6 for p in bad)
        for x in v:
            lag[x] += 2*q[x]-6*((x not in f)+(x not in s))
        assert max(lag) <= 6
        if i < 60 and i % 3 == 2:
            assert max(lag) <= 0
    print("adaptive pairs", i+1)


def improve(v, g, w, t, u):
    # Integer dual weights of sum W, guaranteed minimum t, and
    # a support with no bare pairs. Verify the output directly.
    tops = maxima(v, g)
    c = len(tops[0])
    total = sum(w.values())
    mass = lambda a: sum(w[i] for i in a)
    assert min(map(mass, tops)) == t and (3*c+1)*t > 2*c*total
    assert all(len(p) == 3 or not p <= u for p in conflicts(v, g))
    x = max(w, key=w.get)
    a = {x}
    b = response(a, g, tops)
    remove = set()
    branch = "singleton"
    if b is not None:
        a = b & u
        f = response(a, g, tops)
        branch = "safe"
        if f is not None:
            a = a & f
            assert independent(a, g) and mass(a) >= 2*t-total
            if any(x in p and len(p) == 3 for p in conflicts(v, g)):
                remove = {x}
                branch = "replace"
            else:
                a = a | {x}
                assert independent(a, g)
                branch = "independent"
    new = max(v)+1
    host = (v-remove) | {new}
    edges = {p for p in g if not p & remove} | {e(new, y) for y in a}
    assert rank(host, conflicts(host, edges)) <= c
    def marks(v, g):
        return len(g)-sum(len(p) == 2 for p in conflicts(v, g))
    assert len(host) > len(v) or marks(host, edges) < marks(v, g)
    return branch


def examples():
    # Equal triangle weights. The uniform law on the three pairs
    # proves optimality. A tripartite enlargement gives arbitrary size.
    for h in range(1, 5):
        v = set(range(3*h))
        g = {e(x, y) for x, y in combinations(v, 2) if x//h != y//h}
        assert improve(v, g, dict.fromkeys(v, 1), 2*h, v) == "replace"
    assert improve({0, 1}, set(), {0: 1, 1: 0}, 1, {0}) == "singleton"
    # Separate order-gain control with three private leaves.
    v = set(range(6))
    g = set(pairs({3, 4, 5})) | {e(i, i+3) for i in range(3)}
    # The independent core itself is maximum, every maximum takes at
    # least one core point. Exercise the independent-row test directly.
    tops = maxima(v, g)
    assert response({0, 1, 2}, g, tops) is None
    out = g | {e(6, i) for i in range(3)}
    assert rank(v | {6}, conflicts(v | {6}, out)) == len(tops[0])
    print("order and mark improvements verified")


if __name__ == "__main__":
    schedule()
    examples()
