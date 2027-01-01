"""Finite local checks for PacketOwners. No numerical Ramsey inputs."""
from itertools import combinations
from math import isclose, log
from random import Random

from loaded_forests import pairs, subs, conflicts, safe
from weighted_owners import verify, cover


def adj(v, e):
    return {i: {j for j in v-{i} if frozenset((i, j)) in e} for i in v}


def graph(rng, n):
    v = set(range(n))
    e = set()
    for p in sorted(pairs(v), key=sorted):
        if rng.random() < .65 and not any(
                pairs(q | p) <= e | {p} for q in pairs(v-p)):
            e.add(p)
    return v, e, adj(v, e)


def update(rng, v, e, g):
    a = max(g.values(), key=len)
    if not a:
        return
    weights = {i: rng.randint(1, 6) for i in v}
    total = sum(weights[i] for i in a)
    s = rng.randint(2, 9)
    rem = a.copy()
    classes = []
    for i in sorted(a):
        if i in rem and sum(weights[j] for j in g[i] & rem) > total/s:
            classes.append(rem & g[i])
            rem -= g[i]
    assert len(classes) <= s and all(not pairs(c) & e for c in classes)

    def energy(w, domain):
        return sum(w[i]*w[j] for i, j in e if {i, j} <= domain)

    assert energy(weights, rem) <= total**2/(2*s)+1e-8
    for q in [1, .37]:
        law = [(q/2, rem)]+[(q/(2*s), c) for c in classes]
        law.append((1-sum(p for p, _ in law), set()))
        mean = dict.fromkeys(v, 0.)
        cost = entropy = 0.
        for p, part in law:
            if p <= 0:
                continue
            w = weights.copy()
            for i in a:
                w[i] = w[i]/p if i in part else 0
            for i in v:
                mean[i] += p*w[i]
            cost += p*energy(w, v)
            entropy += p*sum(w[i]*log(w[i]/weights[i]) for i in part)
        assert all(isclose(mean[i], weights[i]) for i in v)
        assert entropy <= total*log(2*s/q)+1e-8
        assert isclose(cost, energy(weights, v)-energy(weights, a)+2*energy(weights, rem)/q)

    # Integrate independent vertex thinning including all triangles.
    probs = {i: weights[i]/8 for i in v}
    tri = [set(q) for q in combinations(v, 3) if pairs(q) <= e]
    expected = 0.
    for z in subs(v):
        p = 1.
        for i in v:
            p *= probs[i] if i in z else 1-probs[i]
        expected += p*sum(q <= z for q in tri)
    assert abs(3*expected-sum(probs[i]*energy(probs, g[i]) for i in v)) < 1e-8


def packets(rng, v, e, g):
    d = max(1, max(map(len, g.values())))
    u = rng.choice([2., 3., 6., 8.])
    k = 2
    labels = set(range(10, 16))
    # Every label is joined by bare edges to an independent set of users.
    seen = {z: set() for z in labels}
    available = {i: set() for i in v}
    for z in labels:
        order = list(v)
        rng.shuffle(order)
        for x in order:
            if not seen[z] & g[x] and rng.random() < .8:
                seen[z].add(x)
                available[x].add(z)
    full = e | {frozenset((x, z)) for z in labels for x in seen[z]}
    bad = conflicts(v | labels, full)
    lists, stalled = {}, {}
    a = {z: set() for z in labels}

    def codeg(x, y):
        return len(g[x] & g[y])

    for x in sorted(v):
        barred = {z for z in labels if sum(codeg(x, y) for y in a[z]) > d*d/u}
        assert len(barred) <= 2*k*u
        ok = available[x]-barred
        if len(ok) < k:
            stalled[x] = (barred, ok)
        else:
            lists[x] = set(rng.sample(sorted(ok), k))
            for z in lists[x]:
                a[z].add(x)
    packet = {i: {z for z in labels if len(g[i] & a[z]) > d/(2*u)} for i in v}
    assert all(len(p) <= 4*k*u for p in packet.values())
    for x, (barred, tried) in stalled.items():
        for z in barred:
            assert sum(z in packet[i] for i in g[x]) > d/(2*u)
        paid = tried.union(*(packet[i] for i in g[x]))
        assert safe((labels-paid) | {x}, bad)
    x = set(lists)
    if x:
        h = e & pairs(x)
        weights = {p: len(lists[i] & lists[j])/k for p in pairs(x)-h for i, j in [tuple(p)]}
        assert sum(w*codeg(i, j) for (i, j), w in weights.items()) <= 2*len(x)*d*d/u+1e-8
        j = verify(x, h, weights, .35, 2.)
        for b in subs(j):
            assert safe(b, bad)
            req = {p & labels for p in bad if p <= labels | b}
            assert 2*cover(req) >= k*len(b)
    return len(x), sum(len(b & available[i]) for i, (b, _) in stalled.items())


def seed(v, e, g):
    bad = conflicts(v, e)
    sets = [a for a in subs(v) if safe(a, bad)]
    cap = max(map(len, sets))
    j = max((a for a in sets if not pairs(a) & e), key=len)
    delta = {b: cap-max(len(a) for a in sets if b <= a) for b in subs(j)}
    for q in range(1, 4):
        y = max((b for b in delta if b), key=lambda b: q*len(b)-delta[b])
        assert q*len(y)-delta[y] >= q-min(delta[frozenset([x])] for x in j)
        for b in subs(j-y):
            assert delta[y | b] >= delta[y]+q*len(b)


if __name__ == "__main__":
    rng = Random(151)
    kept = bars = 0
    for _ in range(200):
        case = graph(rng, 8)
        update(rng, *case)
        seed(*case)
        m, n = packets(rng, *case)
        kept += m
        bars += n
    assert kept and bars
    print("200 update and packet trials passed,", kept, "lists,", bars, "barred requests")
