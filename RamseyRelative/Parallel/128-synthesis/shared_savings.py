"""Direct checks of SharedSavings.md on original bare edges and triangles."""

from collections import Counter
from itertools import permutations, product
from cut_rewiring import conflicts, edge, powers


def covers(rows):
    valid = [u for u in powers(set().union(*rows)) if all(u & e for e in rows)]
    return [u for u in valid if len(u) == len(valid[0])]


def support_check(rows):
    opt = covers(rows)
    points = set().union(*opt)
    for group in powers(points):
        if not any(e <= group for e in rows):
            nb = set().union(*(e for e in rows if e & group))-group
            assert len(nb) >= len(group)
    family = set(rows)
    for e in rows:
        if len(covers(family-{e})[0]) == len(opt[0]):
            family.remove(e)
    kernel = set().union(*family)
    assert kernel == set().union(*covers(family))
    assert points <= kernel
    return kernel


def instance(mismatch):
    # Both candidates see a shared base edge and one private edge each.
    # On T, shared and private bare neighbours duplicate the prices,
    # unless the last contact is moved to a fresh representative.
    x = {0, 1}
    t = {2, 3, 4, 5}
    s = set(range(6, 20))
    g = {edge(i, i+1) for i in range(6, 20, 2)}
    for y, start in [(0, 8), (1, 10), (2, 12), (3, 14), (4, 16), (5, 18)]:
        g.update([edge(y, start), edge(y, start+1)])
    for y in x:
        g.update([edge(y, 6), edge(y, 7), edge(y, y+3)])
    g.update([edge(0, 2), edge(1, 5 if mismatch else 2)])
    bad = conflicts(s | t | x, g)
    safe = lambda u: not any(e <= u for e in bad)
    assert safe(s) and safe(t) and safe(x)
    assert all(len(e & s) == 2 for e in bad if e & s)
    # Six disjoint triangles and two leftover base points certify exact cap.
    assert sum(1 for e in bad if len(e) == 3 and 6 not in e) == 6
    assert len(set().union(*(e for e in bad if len(e) == 3 and 6 not in e))) == 18

    def rows(y, f):
        return {e-{y} for e in bad if y in e and e-{y} <= f}

    def price(ys, f):
        opt = covers(set().union(*(rows(y, f) for y in ys)))
        assert all(safe((f-d) | ys) for d in opt)
        return len(opt[0])

    for y in x:
        assert price({y}, s) == price({y}, t) == 2
    assert price(x, s) == 3 and price(x, t) == 3+int(mismatch)
    if mismatch:
        # The group enters the base, and costs one more on T.
        d = covers(rows(0, s) | rows(1, s))[0]
        v = (s-d) | x
        assert safe(v) and price(x, t)-(len(s)-len(v))-len(x) == 1
        return
    for d0 in covers(rows(0, s)):
        for d1 in covers(rows(1, s)):
            common = d0 & d1
            target = support_check(rows(0, t)) & support_check(rows(1, t))
            saving = 4-price(x, s)
            assert len(common) <= saving <= len(target)


def reserve(left, right):
    a, b = support_check(left), support_check(right)
    pairs = list(zip(sorted(a), sorted(b)))
    used, chosen = set(), 0
    for i, j in pairs:
        l = next((e for e in left if i in e and not e & used), None)
        r = next((e for e in right if j in e and not e & used), None)
        if l and r:
            used.update(l | r)
            chosen += 1
    assert 8*chosen >= len(pairs)


def tuples():
    # Vary the injections with the unordered pair, sharing the same labels.
    labels = range(12)
    covers = {x: {x % 3, (x+1) % 3} for x in labels}
    supports = [{x: {(j, t) for t in covers[x] | {3}} for x in labels}
                for j in range(4)]
    counts, records = Counter(), Counter()
    for x in labels:
        counts.update(product(covers[x], *(row[x] for row in supports)))
    for x, y in permutations(labels, 2):
        common = sorted(covers[x] & covers[y])
        images = [sorted(row[x] & row[y], reverse=bool((x+y+j) % 2))
                  for j, row in enumerate(supports)]
        records.update(zip(common, *images))
    assert sum(records.values()) == 3*8*7
    assert all(v <= counts[key]*(counts[key]-1) for key, v in records.items())
    for j in range(5):
        load = Counter()
        for key, v in records.items():
            load[key[j]] += v
        assert max(load.values()) <= 12*11


if __name__ == '__main__':
    tuples()
    instance(False)
    instance(True)
    for n in (3, 5, 7, 9):
        cycle = {edge(i, (i+1) % n) for i in range(n)}
        path = {edge(i+20, i+21) for i in range(n)}
        reserve(cycle, path | {frozenset({40})})
        support_check({edge(0, j) for j in range(1, n)})
    print("Shared savings, exact cap, critical supports and full reservations passed")
