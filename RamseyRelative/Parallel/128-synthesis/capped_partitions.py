"""Local controls for CappedPartitions, no Ramsey data."""
from itertools import combinations
from shared_diamond_payments import safe
from partition_price import (credit, errors, forbidden, partitions, sets,
                             steps, supports, top)


def g(x, t):
    return min(credit(x), x*credit(t)/t)


def gains():
    for t in (1, 2, 7, 23, 101):
        for b in range(1, 180):
            for a in range(1, b+1):
                bonus = g(a, t)+g(b, t)-g(a+b, t)
                assert bonus+1e-10 >= (g(a, t)/4 if b >= t else 0)
                if a+b <= t:
                    assert abs(bonus) < 1e-10


def test_states():
    # A triangle and a bare path. Internal deletions allow paid splits.
    v = set(range(6))
    edges = set(map(frozenset, [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5)]))
    fs = forbidden(v, edges)
    states = []
    for h in sets(v):
        c = len(next(iter(top(h, forbidden(h, edges)))))
        count = sum(len(tips) >= 2 for tips in supports(h, edges).values())
        for parts in partitions(h):
            if not errors(parts, edges, fs):
                states.append((h, parts, c, count))
    checks = splits = bills = 0
    for t in (2, 3, 4):
        lam, mu, tau = 0.17, 0.09, 0.42

        def score(state):
            h, parts, c, count = state
            return len(h)-lam*c-mu*count+tau*sum(g(len(p), t) for p in parts)

        h, old, c, count = max(states, key=lambda s: (score(s), len(s[0])))
        for host, new, rank, k in states:
            if not host <= h:
                continue
            # (4) permits regrouping. Pick one crossing edge per conflict.
            a = h-host
            pairs = {(min(f & a), min(f & host)) for f in forbidden(h, edges)
                     if f & a and f & host}
            heavy = [p for p, tips in supports(host, edges).items() if len(tips) >= 2]
            fixed = (len(a)-mu*(count-k)-tau*(sum(g(len(q), t) for q in new)
                                              -sum(g(len(p), t) for p in old)))
            price = {z: 1+tau*g(len(q), t)/len(q)-mu*sum(z in p for p in heavy)/2
                     for q in new for z in q}
            local = forbidden(a, edges)
            for x in sets(a):
                if not x or not safe(x, local):
                    continue
                y = {z for i, z in pairs if i in x}
                assert fixed+sum(price[z] for z in y)+1e-10 >= lam*len(x)
                bills += 1
            if not all(any(q <= p for p in old) for q in new):
                continue
            cost = sum(len(p-host)*(1+tau*g(len(p), t)/len(p)) for p in old)
            bonus = 0
            for p in old:
                sizes = sorted(len(q) for q in new if q <= p)
                if sizes and sizes[-1] >= t:
                    bonus += sum(g(a, t) for a in sizes[:-1])
            assert cost+1e-10 >= lam*(c-rank)+mu*(count-k)+tau*bonus/4
            checks += 1
            splits += bonus > 0
    assert splits
    return checks, splits, bills


def resources():
    # Every rim edge has the same external tip. Losing it kills all steps.
    for size in (4, 5, 8):
        rim = set(range(size))
        v = rim | {size}
        e = {frozenset((i, (i+1) % size)) for i in rim}
        edges = e | {frozenset((i, size)) for i in rim}
        fs = forbidden(v, edges)
        assert not errors((rim, {size}), edges, fs)
        assert steps(rim, v, edges, fs) == e
        assert not steps(rim, rim, edges, fs)
        assert forbidden(rim, edges) == e
    # Losing either spine endpoint kills the opposite-tip step.
    p = set(range(4))
    tips = frozenset({2, 3})
    edges = {frozenset(q) for q in combinations(p, 2)}-{tips}
    fs = forbidden(p, edges)
    assert steps(p, p, edges, fs) == {tips}
    for x in (0, 1):
        assert not steps(p-{x}, p-{x}, edges, fs)


def pruning():
    # Scaled finite boundary test. A clique plus isolated vertices.
    # Check (3) by symmetry, then prune one isolated point at a time.
    d, rho, t = 2, 4, 128
    core, outliers = 1024, 15
    for i in range(core+1):
        for j in range(outliers+1):
            x = i+j
            boundary = core-i if i else 0
            if x and core+outliers-x-boundary >= x:
                assert boundary >= rho*t*g(x, t)/credit(t)-8*rho*d
    removed = 0
    while removed < outliers:
        removed += 1
        assert removed < 16*d
    for x in range(1, 16*d):
        assert core-x >= rho*x/4


if __name__ == "__main__":
    gains()
    resources()
    pruning()
    print("CappedPartitions passed. Refinements positive bonuses and cut bills:", test_states())
