"""Local checks for LoadedForests. No Ramsey values required."""
from itertools import combinations
from random import Random

from deficit_routes import partitions, subs
from layered_routes import direct


def pairs(a):
    return {frozenset(p) for p in combinations(a, 2)}


def conflicts(v, edges):
    tri = {frozenset(q) for q in combinations(v, 3) if pairs(q) <= edges}
    return tri | {p for p in edges if p <= v and not any(p <= q for q in tri)}


def safe(a, bad):
    return not any(q <= a for q in bad)


def check(rng, v, edges, fixed=None):
    bad = conflicts(v, edges)
    choices = [a for a in subs(v) if safe(a, bad)]
    cap = max(map(len, choices))
    top = rng.choice([a for a in choices if len(a) == cap])
    t = fixed or frozenset(rng.sample(sorted(top), min(5, max(1, cap-rng.randrange(2)))))
    o = v-t
    b, limit = rng.randint(1, 2), rng.randint(1, 3)
    h, z = (set(), set()) if fixed else (
        {i for i in t if rng.random() < .12}, {x for x in o if rng.random() < .12})
    events = {x: [] for x in o}
    for q in bad:
        a, r = q & t, q & o
        if not a:
            continue
        reservations = [r] if len(r) == 1 else [p for p in bad if r < p <= o]
        for x in r:
            events[x].extend((a, r, p) for p in reservations)
    offers = []
    for x in o:
        for (a, r, p), (aa, rr, pp) in combinations(events[x], 2):
            if a & aa:
                continue
            trigger = r | rr
            assert safe(trigger, bad) == (len(trigger) <= 2 or trigger-{x} not in edges)
            for u in choices:
                if trigger <= u:
                    assert len((a | aa)-u) >= 2
            offers.extend(({i, j}, a | aa, p | pp, trigger) for i in a for j in aa)
    rng.shuffle(offers)

    def shortage(a, rows):
        return direct([a-{min(a)}]*b, rows, [set() for _ in rows])

    f, d, y = [], h.copy(), z.copy()
    batch, used, union = [], set(), set()
    load = dict.fromkeys(t, 0)
    for edge, labels, reserved, trigger in offers:
        if labels & d or reserved & y:
            continue
        if shortage(t, f+[edge]) != b*(len(t)-1)-len(f)-1:
            continue
        f.append(edge)
        y.update(reserved)
        if (safe(trigger, bad) and not used & labels and
                not any(frozenset((x, y0)) in edges for x in trigger for y0 in union)):
            batch.append(trigger)
            used.update(labels)
            union.update(trigger)
        for i in labels:
            load[i] += 1
            if load[i] == limit:
                d.add(i)

    assert safe(union, bad)
    price_paid = min(len(t-u) for u in choices if union <= u)
    assert price_paid >= 2*len(batch)

    def internal(edge, pi):
        return any(edge <= a for a in pi)

    def price(pi):
        return b*(len(pi)-1)-sum(not internal(edge, pi) for edge in f)

    opt = b*(len(t)-1)-len(f)
    cuts = list(partitions(t))
    assert max(map(price, cuts)) == opt
    tight = [pi for pi in cuts if price(pi) == opt]
    pi = min(tight, key=len)
    for a in pi:
        assert all(internal(part, pi) for other in tight for part in other)
        assert not shortage(a, [edge for edge in f if edge <= a])
    assert all(labels & d or reserved & y or internal(edge, pi)
               for edge, labels, reserved, trigger in offers)
    host = {}
    for x in o-y:
        live = [a for a, r, p in events[x] if not a & d and not p & y]
        host[x] = next(part for part in pi if all(part & a for a in live))
    for group in subs(tuple(map(frozenset, pi))):
        a = set().union(*group)-d
        region = {x for x in host if host[x] in group}
        local = conflicts(region, edges)
        for u in subs(region):
            if safe(u, local):
                assert safe(u | (t-a-d), bad)
                assert len(u) <= cap-len(t)+len(d)+len(a)
    return len(f)


if __name__ == "__main__":
    rng = Random(151)
    # The two spines have exterior tips but incompatible triggers.
    graph = pairs("xyw") | pairs("txy") | pairs("sxw")
    assert check(rng, set("xywts"), graph, frozenset("ts")) == 1
    assert frozenset("xy") in conflicts(set("xy"), graph)
    assert frozenset("xy") not in conflicts(set("xyw"), graph)
    # Distinct base conflicts, one requiring a hidden label.
    assert check(rng, set("xijk"), pairs("xij") | pairs("xk"), frozenset("ijk")) == 1
    total = 0
    for _ in range(400):
        vertices = set(range(8))
        density = rng.uniform(.2, .8)
        graph = set()
        for edge in sorted(pairs(vertices), key=sorted):
            if rng.random() < density:
                graph.add(edge)
                if any(pairs(q) <= graph for q in combinations(vertices, 4)):
                    graph.remove(edge)
        total += check(rng, vertices, graph)
    print("LoadedForests: controls and 400 random cases passed,", total, "packed paths")
