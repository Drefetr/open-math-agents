"""Finite regressions for PaymentCeiling. Uses only the standard library."""
from fractions import Fraction
from random import Random
from seed_payment import conflicts, subsets


def check(v, edges, references, rng):
    f = conflicts(v, edges)
    safe = [s for s in subsets(v) if all(not e <= s for e in f)]
    c = max(map(len, safe))
    if references is None:
        references = [s for s in safe if s] + [rng.choice(safe)]
    references = [s for s in references if s]
    w = Fraction(c, sum(map(len, references)))
    m = {x: w*sum(x in a for a in references) for x in v}
    assert sum(m.values()) == c
    p = {}
    r = {}
    for y in safe:
        extensions = [s-y for s in safe if y <= s]
        r[y] = max(map(len, extensions))
        p[y] = w*sum(len(a)-max(len(t & a) for t in extensions) for a in references)
    score = {y: p[y]+r[y]-c for y in safe}
    counts = [0]*5
    for y in safe:
        if not y or any(score[t] > score[y] for t in safe if y <= t):
            continue
        b = c-p[y]
        assert b+c-r[y] == c-score[y]
        strict = all(score[y]-score[t] >= 1 for t in safe if y < t)
        for u in subsets(v-y):
            if any(e & y and e <= u | y for e in f):
                continue
            assert sum(m[x] for x in u) <= b
            counts[0] += 1
            fresh = conflicts(u, edges)
            counts[1] += int(bool(fresh-f))
            ok = [s for s in subsets(u) if all(not e <= s for e in fresh)]
            for sigma in range(1+int(strict)):
                # Maximize bonuses one coordinate at a time in two orders.
                for order in (sorted(u), sorted(u, reverse=True)):
                    bonus = {}
                    for x in order:
                        possible = set(bonus) | {x}
                        room = min(int((p[y | z]-p[y]+sigma)//1)-len(z)
                                   - sum(bonus.get(i, 0) for i in z)
                                   for z in ok if x in z and z <= possible)
                        if room > 0:
                            bonus[x] = room
                    if not bonus:
                        continue
                    counts[2] += 1
                    assert max(len(z)+sum(bonus.get(x, 0) for x in z)
                               for z in ok) <= r[y]
                    labels = frozenset(bonus)
                    restricted = conflicts(labels, edges)
                    counts[3] += int(bool(restricted-fresh))
                    # Explicitly build the full induced funded fibres.
                    pool = frozenset((x, i) for x in labels for i in range(bonus[x]+1))
                    links = {frozenset((a, d)) for a in pool for d in pool
                             if frozenset((a[0], d[0])) in edges}
                    induced = conflicts(pool, links)
                    h = int(b+sigma)
                    assert max(len(s) for s in subsets(pool)
                               if all(not e <= s for e in induced)) <= h
                    counts[4] += int(h < c)
    return counts


def common_parts(t):
    # Each part has t disjoint pair blockers for each exterior vertex.
    parts = [frozenset((i, j, a) for j in range(t) for a in range(2))
             for i in range(3)]
    s = frozenset.union(*parts)
    outside = frozenset(range(2*t))
    edges = {frozenset(((i, j, 0), (i, j, 1))) for i in range(3) for j in range(t)}
    edges.update(frozenset((a, x)) for a in s for x in outside)
    f = conflicts(s | outside, edges)
    assert not any(e <= s or e <= outside for e in f)
    for part in parts:
        for drop in subsets(part):
            if len(drop) < t:
                for x in outside:
                    assert any(e <= (part-drop) | {x} for e in f)
    # A safe set using any outsider takes at most one per internal edge.
    assert len(outside)+3*t <= len(s)


def lost_tip():
    # The hub y is isolated. The two labels have private bare leaves
    # and form a triangle with a. The reference has all points except
    # the labels. Restricting to funded fibres removes the only tip.
    v = frozenset("yxza1234")
    labels = frozenset("xz")
    edges = {frozenset(e) for e in ("xz", "xa", "za", "x1", "x2", "z3", "z4")}
    f = conflicts(v, edges)
    safe = [s for s in subsets(v) if not any(e <= s for e in f)]
    ref = v-labels
    cap = max(map(len, safe))
    assert cap == len(ref)
    def price(s):
        return cap-max(len((t-s)&ref) for t in safe if s <= t)
    y = frozenset("y")
    assert max(price(s)+max(len(t-s) for t in safe if s <= t)
               for s in safe if y <= s) == cap == price(y)+cap-1
    assert all(price(y | z)-price(y) >= 2*len(z) for z in subsets(labels))
    assert labels not in conflicts(v-y, edges)
    assert labels in conflicts(labels, edges)
    pool = frozenset("xXzZ")
    links = {frozenset((u, w)) for u in "xX" for w in "zZ"}
    ff = conflicts(pool, links)
    assert max(len(s) for s in subsets(pool) if not any(e <= s for e in ff)) == 2
    assert 2 <= cap-price(y) < cap


if __name__ == "__main__":
    lost_tip()
    print("Dedicated lost-tip restriction passed")
    rng = Random(151)
    rows = []
    v = frozenset(range(7))
    for _ in range(55):
        edges = {a for a in subsets(v) if len(a) == 2 and rng.random() < .4}
        if any(all(e in edges for e in subsets(a) if len(e) == 2)
               for a in subsets(v) if len(a) == 4):
            continue
        rows.append(check(v, edges, None, rng))
        rows.append(check(v, edges, [frozenset([x]) for x in v], rng))
        f = conflicts(v, edges)
        safe = [a for a in subsets(v) if a and all(not e <= a for e in f)]
        rows.append(check(v, edges, [rng.choice(safe)], rng))
    for t in (2, 4, 6):
        common_parts(t)
    print("Clearings, changed supports, funded trials, random changed restrictions, smaller caps:",
          *map(sum, zip(*rows)))
