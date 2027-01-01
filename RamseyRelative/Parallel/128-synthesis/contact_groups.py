"""Deterministic tests of ContactGroups.md. Standard library only."""
from random import Random
from seed_payment import conflicts, subsets
from return_slots import edge, independent


def hit(s, group):
    return any(t <= s for t in group)


def verify(v, e, row, bonus, cap, stats):
    safe = [s for s in subsets(v) if independent(s, conflicts(v, e))]
    assert row in safe
    d = {s: cap - len(s) - sum(bonus[x] for x in s) for s in safe}
    h = min(d.values())
    assert h >= 0
    tests = {a for a in e if a <= row}
    tests |= {frozenset([x]) for x in row - set().union(*tests)}
    u = min(d[s] for s in safe if not hit(s, tests))
    groups, supports, history = [], [], []
    available = row
    while True:
        slack = {s: d[s] - h - sum(not hit(s, g) for g in groups) for s in safe}
        assert min(slack.values()) == 0
        tight = {s for s in safe if not slack[s]}
        if history:
            assert history[-1] <= tight
        history.append(tight)
        for s in tight:
            for x in v - s:
                if s | {x} in d:
                    assert x not in available and x in row and not bonus[x]
        choices = []
        for a in subsets(available):
            g = {t for t in tests if t <= a}
            if all(hit(s, g) for s in tight):
                choices.append((len(a), g))
        if not choices:
            assert any(not hit(s, {t for t in tests if t <= available})
                       for s in tight)
            break
        size, group = min(choices, key=lambda pair: pair[0])
        for t in list(group):
            if all(hit(s, group - {t}) for s in tight):
                group.remove(t)
        support = frozenset().union(*group)
        assert len(support) == size
        if supports:
            assert len(supports[-1]) <= size
        groups.append(group)
        supports.append(support)
        available -= support

    r = len(groups)
    assert u >= h + r
    for i, group in enumerate(groups):
        for t in group:
            assert any(t <= s and not hit(s, group - {t})
                       and all(hit(s, g) for g in groups[i+1:])
                       for s in history[i])
    for j in range(4):
        q = 2**j
        i = sum(len(a) <= q for a in supports)
        rest = row - set().union(*supports[:i])
        for a in subsets(rest):
            if len(a) <= q:
                assert any(not hit(s, {t for t in tests if t <= a})
                           and all(hit(s, g) for g in groups[i:])
                           for s in history[i])
        for xset in subsets(v - row):
            if not xset or not independent(xset, e):
                continue
            blockers = {t - xset for t in conflicts(v, e) if t & xset}
            if not blockers <= tests:
                continue
            contacts = frozenset().union(*blockers)
            if len(contacts) > q:
                continue
            a = min(d[s] for s in safe if xset <= s)
            if a > h + i:
                assert sum(1 + bonus[x] for x in contacts - rest) >= (
                    a - h - i + min(1 + bonus[x] for x in xset))
                stats[5] += 1
    stats[0] += 1
    stats[1] += r
    stats[2] += sum(len(t) == 2 for g in groups for t in g)
    stats[3] += sum(bonus[x] for a in supports for x in a)
    if h + r > 2:
        return
    # Build the actual graph using the empty, edge or pentagon template.
    m = (0, 2, 5)[h+r]
    labels = [0, 2][:r]
    template = {edge(i, (i+1) % m) for i in range(m)}
    sites = set(range(m)) - set(labels)
    rows = {s: set().union(*(a for a, i in zip(supports, labels)
                             if edge(i, s) in template)) for s in sites}
    for s in range(m, m + u - h - r):
        rows[s] = row
    old = {(x, i) for x in v for i in range(1 + bonus[x])}
    out = old | set(rows)
    if len(out) > 14:
        return
    edges = {edge(x, y) for x in old for y in old if edge(x[0], y[0]) in e}
    edges |= {a for a in template if a <= sites}
    edges |= {edge(x, s) for x in old for s in rows if x[0] in rows[s]}
    bad = conflicts(out, edges)
    assert len(out) == len(v) + sum(bonus) + m-r + u-h-r
    assert all(len(s) <= cap or not independent(s, bad) for s in subsets(out))
    stats[4] += 1


def main():
    rng = Random(151)
    stats = [0]*6
    for _ in range(180):
        v = frozenset(range(6))
        e = {t for t in subsets(v) if len(t) == 2 and rng.random() < .32}
        if any(all(t in e for t in subsets(a) if len(t) == 2)
               for a in subsets(v) if len(a) == 4):
            continue
        bad = conflicts(v, e)
        safe = [s for s in subsets(v) if independent(s, bad)]
        row = rng.choice([s for s in safe if not any(s < t for t in safe)])
        bonus = [rng.randrange(2) if rng.random() < .45 else 0 for x in v]
        cap = max(len(s) + sum(bonus[x] for x in s) for s in safe)
        verify(v, e, row, bonus, cap + rng.randrange(2), stats)
    # A maximum forced to use a marked pair by extra weights.
    verify(frozenset(range(3)), {edge(0,1), edge(1,2), edge(0,2)},
           frozenset([0,1]), [1,1,0], 4, stats)
    # One centre loses a full independent neighbourhood on insertion.
    verify(frozenset(range(5)), {edge(0, j) for j in range(1, 5)},
           frozenset(range(1, 5)), [0,2,2,2,2], 12, stats)
    assert min(stats) > 0
    print("instances, groups, pair tests, supported bonuses, outputs, centre prices:", *stats)


if __name__ == "__main__":
    main()
