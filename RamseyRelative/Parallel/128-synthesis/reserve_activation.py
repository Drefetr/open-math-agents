"""Exact local checks for ReserveActivation. No asymptotic claim from tests."""
from fractions import Fraction as F
from itertools import combinations
from shared_diamond_payments import sets


def process():
    # One shared edge, several repeated neighbourhoods. A small cutoff
    # forces real adaptive skips, without needing large examples.
    x = set(range(6))
    edges = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)}
    adj = {i: {j for j in x if (min(i, j), max(i, j)) in edges} for i in x}
    groups = [{0, 1, 2, 3}, {1, 2, 3, 4}, {0, 1, 4, 5}, {2, 3, 4, 5}]
    s, cutoff = 3, 12
    law = [(F(1), dict.fromkeys(x, 1), set(), set())]
    for i, group in enumerate(groups):
        out = []
        for prob, w, active, skipped in law:
            z = sum(w[j] for j in group)
            if z > cutoff:
                out.append((prob, w, active, skipped | {i}))
                continue
            rem, classes = group.copy(), []
            for j in sorted(group):
                c = rem & adj[j]
                if s*sum(w[t] for t in c) > z:
                    assert not any(a in c and b in c for a, b in edges)
                    rem -= c
                    classes.append(c)
            assert len(classes) <= s
            classes += [set()]*(s-len(classes))
            local = [(F(1, 2), set(), True), (F(1, 4), rem, False)]
            local.extend((F(1, 4*s), c, False) for c in classes)
            branches = []
            for p, keep, fire in local:
                new = {j: w[j] if j not in group else
                       w[j]/p if j in keep else 0 for j in x}
                branches.append((p, new))
                out.append((prob*p, new, active | ({i} if fire else set()), skipped))
            for j in x:
                assert sum(p*t[j] for p, t in branches) == w[j]
            inside = F(0)
            for a, b in edges:
                prod = sum(p*t[a]*t[b] for p, t in branches)
                if {a, b} <= group:
                    inside += prod
                else:
                    assert prod == w[a]*w[b]
            assert inside <= F(2*z*z, s)
        law = out
        assert sum(p for p, *_ in law) == 1
        assert sum(p*sum(w.values()) for p, w, *_ in law) == len(x)
        assert sum(p for p, _, _, skip in law if i in skip) <= F(len(group), cutoff)
    assert any(skip for _, _, _, skip in law)
    for _, w, active, _ in law:
        assert all(not w[j] for i in active for j in groups[i])
    return len(law)


def thinning():
    # Correlated good outcomes and unequal one-point probabilities.
    v = set(range(5))
    raw = [(set(a), F(1, 32)) for a in sets(v) if a != {0, 1}]
    law = [(a, p*F(32, 31)) for a, p in raw]
    keep = {i: F(1, 4)/sum(p for a, p in law if i in a) for i in v}
    assert len(set(keep.values())) > 1
    levels = sorted({F(0), F(1), *keep.values()})
    joint = [(set(i for i in a if keep[i] >= hi), p*(hi-lo))
             for a, p in law for lo, hi in zip(levels, levels[1:])]
    assert all(sum(p for a, p in joint if i in a) == F(1, 4) for i in v)
    for i, j in combinations(v, 2):
        assert sum(p for a, p in joint if {i, j} <= a) >= F(1, 32)
    for n in sets(v):
        bill = sum(p*max(0, len(n & a)-1) for a, p in joint)
        assert bill >= max(0, F(len(n)-1, 32), F(len(n), 4)-1)


def grouping():
    # Synthetic increasing comparison profile for the potential calculation.
    for h in range(1, 22):
        profile = [i*(i+1) for i in range(h)]
        for u in (1, 5, 47, 120, 510):
            initial = u
            steps = 0
            while u:
                g = sum(t < u for t in profile)
                u -= (g+3)//4
                steps += 1
            assert steps <= 4*(F(initial, h) + sum(
                F(profile[j], j*(j+1)) for j in range(1, h)))


if __name__ == "__main__":
    thinning()
    grouping()
    print("ReserveActivation passed. Exact terminal branches:", process())
