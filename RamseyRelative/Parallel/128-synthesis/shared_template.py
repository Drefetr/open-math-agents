"""Finite controls for SharedTemplate.md, independent of any Ramsey table."""
from itertools import product
from fractions import Fraction
from cut_rewiring import conflicts, edge, powers
from matched_contacts import nb


def scan():
    # Decode only from the unordered record, including scans with skipped vertices.
    vertices = set(range(10))
    graph = {edge(i, j) for i in range(5) for j in range(5, 10) if i != j-5}

    def encode(selected, t):
        live = set(vertices)
        record = set()
        while len(record) < t:
            v = max(live, key=lambda x: (len(nb(graph, x) & live), -x))
            live.remove(v)
            if v in selected:
                record.add(v)
                live -= nb(graph, v)
        return frozenset(record), live

    for group in powers(vertices):
        if len(group) < 2 or any(e <= group for e in graph):
            continue
        t = len(group)//2
        record, rest = encode(group, t)
        assert encode(record, t) == (record, rest)
        assert group-record <= rest


def certificates():
    # A record may occur after the sites it certifies. Each list consists
    # of two disjoint blockers, some of them triangle pairs.
    lists = [[{0}, {1, 2}], [{1}, {3}], [{2, 4}, {0}], [{4}, {5}]]
    points = set(range(6))
    footprints = [set.union(*row) for row in lists]
    path = [{0, 1}, {1, 2}]
    # Compare the joint marginal of sites on either side of an intervening site.
    mass = {}
    def assign(history, weight):
        if len(history) == 3:
            pair = history[0], history[2]
            mass[pair] = mass.get(pair, 0) + weight
            return
        v = len(history)
        allowed = [x for x in range(4)
                   if all({i, v} not in path or not footprints[x] & footprints[y]
                          for i, y in enumerate(history))]
        assert allowed
        for x in allowed:
            assign(history+[x], weight/len(allowed))
    assign([], Fraction(1))
    assert sum(mass.values()) == 1 and max(mass.values()) <= Fraction(1, 4)
    successes = failures = 0
    for chosen in product(range(4), repeat=5):
        blocks = [b for x in chosen for b in lists[x]]
        hit = next(d for d in powers(points) if all(b & d for b in blocks))
        if len(hit) >= len(chosen):
            successes += 1
            continue
        failures += 1
        union = set()
        size = 0
        for x in reversed(chosen):
            if not footprints[x] & union:
                union |= footprints[x]
                size += 1
        assert 2*size <= len(hit) < len(chosen)
        assert len(union) < 2*len(chosen)
        assert all(footprints[x] & union for x in chosen)
    assert successes and failures


def output():
    # Two deleted isolated points reduce the old rank from 13 to 11.
    # The small group {13,14} fails expansion, larger groups pay.
    old = set(range(13)) | {20}
    x = [6, 7]
    y = [13, 14]
    z = [18, 19]
    sites = set(range(13, 18))
    template = {edge(i, 17) for i in range(13, 17)}
    g = {edge(12, i) for i in set(range(6)) | {20}} | {edge(1, 2)}
    g |= {edge(6, 8), edge(6, 9), edge(7, 10), edge(7, 11)}
    bank = old-{6, 7, 9, 11, 12}
    bad = conflicts(old, g)
    choices = [t for t in powers(old) if not any(e <= t for e in bad)]
    assert max(map(len, choices)) == 11
    assert all(len(bank-u) <= 13-len(u)-2 for u in choices if 13-len(u) < 4)
    rows = {13: {0}, 14: {0}, 15: {1, 2, 3}, 16: {4, 5}, 17: {20}}
    f = g | template | {edge(v, u) for v in rows for u in rows[v]}
    for a, b, c in zip(x, y, z):
        f.add(edge(a, b))
        f |= {edge(c, u) for u in nb(g, a) | nb(template, b)}
    new_bad = conflicts(old | sites | set(z), f)
    assert bad <= new_bad and template <= new_bad
    assert all(not set.intersection(*(nb(f, u) for u in e))
               for e in new_bad if len(e) == 3)
    for group in powers(sites):
        if any(e <= group for e in template):
            continue
        blocks = [e & old for e in new_bad if e-old and e-old <= group and e & bank]
        cost = min(len(d) for d in powers(set(range(6)) | {20}) if all(d & b for b in blocks))
        if len(group) >= 3:
            assert cost >= len(group)
        if group == {13, 14}:
            assert cost == 1
    states = set()
    for fresh in powers(sites | set(z)):
        tests = [e & old for e in new_bad-bad if e-old <= fresh]
        for u in choices:
            if any(e <= u for e in tests):
                continue
            t, actual = set(u), fresh & sites
            virtual = set()
            for a, b, c in zip(x, y, z):
                if c in fresh:
                    if a in u:
                        virtual.add(b)
                    else:
                        t.add(a)
            states.add((len(actual), len(virtual)))
            assert not any(e <= t for e in bad)
            assert not any(e <= actual | virtual for e in template)
            assert len(t)+len(actual | virtual) == len(u)+len(fresh) <= 13
            if 13-len(t) < 4:
                assert len(bank-t) <= 13-len(t)-2
            assert len(bank-t) >= len(virtual)+(len(actual) if len(actual) >= 3 else 0)
    assert {(2, 0), (3, 1), (0, 2)} <= states


if __name__ == "__main__":
    scan()
    certificates()
    output()
    print("Record replay, blocker certificates, marginal bounds and shared decoding passed.")
