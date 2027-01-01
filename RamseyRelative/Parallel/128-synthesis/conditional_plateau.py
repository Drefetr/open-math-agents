"""Finite checks for ConditionalPlateau. Exact rational arithmetic."""
from collections import Counter
from fractions import Fraction
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets

stats = Counter()
rng = Random(151)


def run(v, edges, j, regions, frozen, q=4, h=3):
    b = q//2
    orig = conflicts(v, edges)
    c = rank(v, orig)
    choices = subsets(range(len(regions)))
    restore = {a: frozenset().union(*(regions[i] for i in a)) for a in choices}
    y = frozenset().union(*regions)
    costs, trials = {}, {}
    for d in subsets(v-j):
        u = {x: Fraction(b) for x in j}
        trials[d] = []
        for a in choices:
            host = (v-y | restore[a])-d
            rules = orig if frozen else conflicts(host, edges)
            for t in subsets(host):
                active = t & j
                if not active or not safe(t, rules):
                    continue
                ratio = Fraction((c-len(t))*h+len(a), h*len(active))
                trials[d].append((ratio, a, t))
                for x in active:
                    u[x] = min(u[x], ratio)
        costs[d] = u
        # Inspect every old projection with all eligible fibres taken.
        bonuses = {x: int(u[x]) for x in j}
        exterior = v-(y | d)
        physical = conflicts(exterior, edges)
        for t in subsets(exterior):
            if safe(t, physical):
                assert len(t)+sum(bonuses[x] for x in t & j) <= c
                stats["copy projections"] += 1
        if not frozen and not y:
            floor = min((Fraction(c-len(t), len(t & j))
                         for _, _, t in trials[d] if len(t & j) >= 2), default=b)
            if floor >= b:
                for x in j:
                    assert u[x] == min(b, c-max(len(t) for _, _, t in trials[d] if x in t))
                stats["integer charge"] += 1

    d = max(costs, key=lambda s: sum(costs[s].values())-2*len(s))
    if any(sum(map(int, u.values())) > len(y | k) for k, u in costs.items()):
        stats["funded"] += 1
        return
    assert len(d) <= len(y)+len(j)
    for z in subsets(v-(d | j)):
        base, after = costs[d], costs[d | z]
        eta = {x: after[x]-base[x] for x in j}
        assert min(eta.values()) >= 0 and sum(eta.values()) <= 2*len(z)
        for x in j:
            if after[x] >= b:
                continue
            _, a, t = next(entry for entry in trials[d | z]
                           if entry[0] == after[x] and x in entry[2])
            l = len(t & j)
            for _, new, s in trials[d]:
                if x not in s:
                    continue
                rhs = base[x]*(l-len(j & s))+Fraction(len(new)-len(a), h)+l*eta[x]
                assert len(s)-len(t) <= rhs
                stats["comparisons"] += 1
                if len(s & j) >= l and Fraction(len(new)-len(a), h)+l*eta[x] < 1:
                    assert len(s) <= len(t)
                    if s & z:
                        stats["released"] += 1
            for p in subsets(j-t):
                # Minimum cover of all original blockers, by direct insertion.
                need = min(len(o) for o in subsets(t-j) if safe((t-o)|p, orig))
                through = max(len(s) for s in subsets(v) if (t & j)|p <= s and safe(s, orig))
                assert need >= len(p)+len(t)-through
                if need and p:
                    stats["blockers"] += 1


def control(m, q):
    path = {e(i, i+1) for i in range(3)}
    v = set(range(4))
    c = 2+2*m*(q+1)
    for deleted in (0, 1):
        ratios = []
        for l in range(m+1):
            total = l+(1-deleted if l else 2)
            for i in range(m):
                banned = ({0} if i < l else set()) | ({3} if l > int(i < l) else set())
                total += (q+1)*rank(v-banned, path)
            assert c-total == (q*l+1 if l >= 2 else 0)+deleted*int(l > 0)
            if l:
                ratios.append(Fraction(c-total, l))
            assert total+deleted*l <= c
        assert min(ratios) == deleted
    stats["controls"] += 1


for _ in range(22):
    v = frozenset(range(7))
    j = frozenset(range(3))
    edges = {f for f in pairs(v) if not f <= j and rng.random() < .40}
    if any(len(t) == 4 and all(f in edges for f in pairs(t)) for t in subsets(v)):
        continue
    regions = [{3, 4}, {4, 5}] if rng.random() < .7 else []
    for frozen in (True, False):
        run(v, edges, j, regions, frozen)
# Explicitly exercise the funded alternative and the singleton charge.
v = frozenset(range(7))
run(v, {e(i, j) for i in (0, 1, 2, 3) for j in (4, 5, 6)}, {0, 1, 2}, [], False)
run(v, {e(i, j) for i in (0, 1) for j in range(2, 7)}, {0, 1}, [], False, q=2)
for m, q in ((2, 4), (5, 7), (43, 32)):
    control(m, q)
print(dict(stats))
assert all(stats[key] for key in ("funded", "copy projections", "released", "blockers", "integer charge"))
