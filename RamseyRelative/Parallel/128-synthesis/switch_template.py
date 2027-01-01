"""Finite structural checks for SwitchTemplate. No Ramsey-number search."""
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets

rng = Random(151)


def requests(a, b, g, q, graph, short=True):
    labels = set(range(len(a)))
    req = {v: {i for i in labels if e(i, v) in graph} for v in q-labels}
    out = {v: {a[i] for i in d} for v, d in req.items()}
    for j in labels:
        eligible = set().union(*(d for v, d in req.items() if e(j, v) not in graph))
        k = {j}
        while True:
            more = {i for i in labels-k if (i in eligible or not short)
                    and any(e(b[l], a[i]) in g for l in k)}
            if not more:
                break
            k.update(more)
        out[j] = {b[i] for i in k}
    return out


def build(v, g, a, b, q, graph, short):
    assert not v & q
    w = v-set(a.values())-set(b.values())
    f = conflicts(v, g)
    req = requests(a, b, g, q, graph, short)
    rows = {i: {x for x in w if any(e(x, y) in g for y in req[i])} for i in q}
    obs = set()
    for i, r in rows.items():
        obs.update(c | {i} for c in f if c <= r)
        bare = {x for x in r if any(e(x, y) in f for y in req[i])}
        obs.update(c | {i} for c in g if c <= r and c & bare)
    for i, j in graph:
        obs.update(frozenset((i, j, x)) for x in rows[i] & rows[j])
    for c in f:
        if len(c) == 3 and len(c & w) == 1 and max(len(c & set(a.values())), len(c & set(b.values()))) == 2:
            p, r = c-w
            for i in q:
                for j in q:
                    if p in req[i] and r in req[j] and (i == j or e(i, j) not in graph):
                        obs.add((c & w) | {i, j})
    assert all(c & q and c & w and len(c) <= 4 for c in obs)
    return req, rows, obs


def install(w, g, q, graph, rows, obs, z):
    assert all(c & z for c in obs)
    out = (w | q)-z
    edges = {c for c in g | graph if c <= out} | {
        e(i, x) for i in q-z for x in rows[i]-z}
    f = conflicts(out, edges)
    assert all(c in f for c in graph if c <= out)
    return out, f


def small():
    tested = switches = mixed = 0
    # Random small triangle-free templates, relabelled along one actual maximum.
    for _ in range(170):
        q = set(range(rng.randrange(4, 9)))
        graph = set()
        for c in pairs(q):
            if rng.random() < .43 and conflicts(q, graph | {c}) == graph | {c}:
                graph.add(c)
        l = max((s for s in subsets(q) if safe(s, graph)), key=len)
        order = sorted(l)+sorted(q-l)
        graph = {frozenset(order.index(x) for x in c) for c in graph}
        t = len(l)
        if t > 4:
            continue
        a = dict(enumerate(range(20, 20+t)))
        b = dict(enumerate(range(30, 30+t)))
        aa, bb = set(a.values()), set(b.values())
        w = set(range(40, 45))
        v = w | aa | bb
        g = {c for c in pairs(v) if rng.random() < .25 and not (c <= aa or c <= bb)}
        try:
            f = conflicts(v, g)
        except AssertionError:
            continue
        cap = rank(v, f)
        for short in (False, True):
            req, rows, obs = build(v, g, a, b, q, graph, short)
            for s in subsets(q):
                if not safe(s, graph):
                    continue
                use = set().union(*(req[i] for i in s))
                taken = {a[i] for i in a if a[i] in use and b[i] not in use} | (use & bb)
                assert len(taken) >= len(s) and safe(taken, f)
                switches += bool(use-taken)
            for allow_sites in (False, True):
                z = set()
                for c in sorted(obs, key=lambda x: (len(x), sorted(x))):
                    if not c & z:
                        z.add(rng.choice(sorted(c if allow_sites else c & w)))
                out, fo = install(w, g, q, graph, rows, obs, z)
                assert len(out) == len(v)+len(q)-2*t-len(z) and rank(out, fo) <= cap
                tested += 1
                mixed += bool(z & q and z & w)
    assert switches and mixed
    print("rank checks, switched selections, mixed covers:", tested, switches, mixed)


def separation():
    # Two disjoint copies of the even-subset graph. No optimality needed.
    p = [i for i in range(32) if i.bit_count() % 2 == 0]
    base = {c for c in pairs(p) if (min(c)^max(c)).bit_count() == 4}
    l = {0, 3, 5, 9, 17}
    assert safe(l, base) and rank(set(p), base) == len(l)
    order = sorted(l)+sorted(set(p)-l)
    graph = set()
    for k in range(2):
        names = [5*k+i for i in range(5)] + [10+11*k+i for i in range(11)]
        graph.update(frozenset(names[order.index(x)] for x in c) for c in base)
    q = set(range(32))
    assert conflicts(q, graph) == graph
    t = 10
    a = {i: 100+i for i in range(t)}
    b = {i: 200+i for i in range(t)}
    aa, bb = set(a.values()), set(b.values())
    g = {e(a[i], b[j]) for i in a for j in b if i%2 or j%2 == 0}
    private = {x: x+300 for x in aa | bb}
    g.update(e(x, y) for x, y in private.items())
    ha, hb = {601, 602}, {603, 604}
    g.update(e(x, y) for x in aa | bb for y in (ha if x in aa else hb))
    contacts = set(private.values()) | ha | hb
    g.update(e(x, x+1000) for x in contacts)
    w = contacts | {x+1000 for x in contacts}
    v = aa | bb | w
    _, rows, obs = build(v, g, a, b, q, graph, False)
    out, _ = install(w, g, q, graph, rows, obs, ha)
    assert len(out) == len(v)+t
    # Adding back labels on private neighbours reconstructs the template.
    ext = {c for c in graph if min(c) >= t}
    ext.update(e(i, j) for i in range(t) for j in q-set(range(t))
               if private[a[i]] in rows[j])
    assert ext == graph and len(out)-t == len(v)
    print("full and fixed-pool gains for the chosen template:", t, 0)


if __name__ == "__main__":
    small()
    separation()
