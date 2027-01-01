"""Finite checks of pooled returns, frozen banks and the two-bank control."""
from itertools import combinations
from random import Random
from seed_payment import conflicts, subsets


def safe(t, f):
    return not any(c <= t for c in f)


def largest(v, f):
    return max((t for t in subsets(v) if safe(t, f)), key=len)


def matching(options):
    owner = {}

    def try_one(i, seen):
        for x in options[i]:
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or try_one(owner[x], seen):
                owner[x] = i
                return True
        return False

    return all(try_one(i, set()) for i in range(len(options)))


def check_banks(v, f, rng):
    w = v
    count = 0
    for _ in range(2):
        r = largest(w, f)
        w -= r
        for y in subsets(w):
            if not y or not safe(y, f):
                continue
            pay = {j: min(len(a) for a in subsets(r) if safe((r-a) | j, f))
                   for j in subsets(y) if j}
            assert all(pay[j] >= len(j) for j in pay)
            k = min(pay[j]//len(j) for j in pay)
            s = largest_with(y, v, f)
            lists = {x: set() for x in y}
            for c in f:
                if c <= r | y:
                    i = rng.choice(sorted(c & y))
                    lists[i].add(rng.choice(sorted(c-s)))
            assert matching([lists[i] for i in y for _ in range(k)])
            count += 1
    return count


def largest_with(y, v, f):
    return max((y | a for a in subsets(v-y) if safe(y | a, f)), key=len)


def test_hosts():
    rng = Random(151)
    assignments = tests = threats = 0
    for _ in range(60):
        v = frozenset(range(8))
        edges = {frozenset(e) for e in combinations(v, 2) if rng.random() < .42}
        try:
            f = conflicts(v, edges)
        except AssertionError:
            continue
        assignments += check_banks(v, f, rng)
        for t in subsets(v):
            if not safe(t, f):
                continue
            a = frozenset(x for x in v-t if safe(t | {x}, f))
            mixed = {c for c in f if len(c) == 3 and c <= a and
                     any(len(e) == 3 and len(e & t) == 1 and e-t <= c for e in f)}
            q = next(x for x in subsets(a) if all(x & e for e in mixed))
            residual = conflicts(a-q, edges)
            for p in subsets(a-q):
                if safe(p, residual):
                    assert safe(t | p, f)
                    tests += 1
            threats += bool(mixed)
    assert min(assignments, tests, threats) > 0
    print("layer assignments, returns, mixed triangle lists:", assignments, tests, threats)


def block(n, cyclic, ports):
    v = frozenset(range(1, n+1))
    edges = {frozenset((i, i+1)) for i in range(1, n)}
    if cyclic:
        edges.add(frozenset((1, n)))
    f = conflicts(v, edges)
    banks = [frozenset((1, 3)), frozenset((2, 4))]
    assert all(safe(b, f) for b in banks)
    assert len(largest(v, f)) == 2
    through = [u for u in subsets(v-ports) if safe(u, f)]
    top = max(map(len, through))
    terms = []
    for u in through:
        if len(u) == top:
            terms.append([{z for z in u if any({z, x} in edges for x in b & ports)}
                          for b in banks])
    if cyclic:
        for z in subsets(v):
            assert min(len(pair[0] & z) for pair in terms) == int({2, 5} <= z)
            assert all(not pair[1] for pair in terms)
    elif len(ports) == 1:
        assert all(safe((u-{2}) | ports, f) for u in through)
        assert terms == [[{2}, set()]]
    else:
        assert safe(ports, f)
        assert all(sum(map(len, pair)) == 1 for pair in terms)
    return top, max(len(u-{2}) if n == 4 and len(ports) == 1 else len(u)
                    for u in through)


def control():
    owned = block(4, False, frozenset({1}))
    private = block(5, True, frozenset({1}))
    last = block(4, False, frozenset({1, 4}))
    for a in [2, 5, 37, 1009]:
        h = 9*a-1
        cap = 2*(17*a+2)
        blocks = [(8*a, owned), (8*a+2, private), (a, last)]
        assert 1+sum(n*t[0] for n, t in blocks) == cap-a+1
        assert 1+h+sum(n*t[1] for n, t in blocks) == cap
        assert h-8*a == a-1
        assert 2*(h-a+1)-5*a == 11*a > h
        print("parameter, pooled gain, single-bank cost floor:", a, h-8*a, 11*a)


if __name__ == "__main__":
    test_hosts()
    control()
