"""Direct checks of recomputed rows, safe selections and physical supports."""
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets

rng = Random(151)


def closure(i_set, w, g, bad, one_round=False):
    edges = [p for p in g if p <= w]
    rows = {i: {x for x in w if e(i, x) in bad} for i in i_set}
    cert = {(i, x): {x} for i in i_set for x in rows[i]}
    for p in edges:
        tips = [z for z in w-p if all(e(z, x) in g for x in p)]
        if not tips:
            continue
        for i in i_set:
            if all(e(i, x) in g for x in p):
                rows[i].update(p)
                for x in p:
                    cert[i, x] = set(p) | {tips[0]}
    initial = dict(cert)
    if not one_round:
        while True:
            size = len(cert)
            for p in edges:
                if not any(p <= row for row in rows.values()):
                    continue
                for i in i_set:
                    if not all(e(i, x) in g for x in p):
                        continue
                    for x in p-rows[i]:
                        witness = next(c for (j, a), c in initial.items()
                                       if x == a and len(c) == 3)
                        assert len(witness | p) == 4
                        assert sum(all(e(j, a) in g for a in p) for j in i_set) >= 2
                        cert[i, x] = witness | p
                        rows[i].add(x)
            if len(cert) == size:
                break
    out = set(edges) | {e(i, x) for i in i_set for x in rows[i]}
    return out, rows, cert


def check(labels, w, g, bad):
    out, rows, cert = closure(labels, w, g, bad)
    f = conflicts(labels | w, out)
    assert all(c in bad for c in f if len(c) == 2 and c & labels)
    for s in subsets(w):
        if not safe(s, f):
            continue
        a = {i for i in labels if safe(s | {i}, f)}
        assert a == {i for i in labels if safe(s | {i}, bad)}
        assert safe(s | a, bad)
    return rows, cert


def trials():
    labels = set(range(4))
    totals = [0]*4
    for _ in range(240):
        w = set(range(4, 12))
        v = w | labels
        g = {p for p in pairs(v) if not p <= labels and rng.random() < .34}
        try:
            bad = conflicts(v, g)
        except AssertionError:
            continue
        totals[0] += 1
        used, spent = set(), set()
        previous = g
        while True:
            rows, cert = check(labels, w, g, bad)
            live = {e(i, x) for i in labels for x in rows[i]}
            assert live <= previous
            previous = live
            totals[1] += sum(len(c) == 4 for c in cert.values())
            paths = [(i, x, y, j) for i, j in pairs(labels) if e(i, j) not in used
                     for x in rows[i] for y in rows[j] if x == y or e(x, y) in g]
            if not paths:
                break
            i, x, y, j = rng.choice(paths)
            support = cert[i, x] | cert[j, y]
            assert {x,y} <= support <= w and len(support) <= 8 and not support & spent
            totals[2] += 1
            totals[3] += len(support) > len({x,y})
            spent.update(support)
            used.add(e(i, j))
            w -= support
    assert min(totals) > 0
    return totals


def controls():
    labels = set('ab')
    w = set('xypqzw')
    g = {e(*p) for p in 'ax ay ap aq bx by xy xp xz pz yq yw qw'.split()}
    f = conflicts(labels | w, g)
    out, _, cert = closure(labels, w, g, f)
    assert out == g and len(cert['b','x']) == 4
    early, _, _ = closure(labels, w, g, f, True)
    assert early == g - {e('b', x) for x in 'xy'}
    stripped = conflicts(labels | w, early)
    for h in (2, 3, 10, 1000):
        def cap(bad):
            return max(sum({'x':3*h, 'y':3*h, 'b':h}.get(x, 1) for x in s)
                       for s in subsets(labels | w) if safe(s, bad))
        assert cap(f) == 6*h+2 and cap(stripped) == 7*h+2
    for x in w:
        check(labels, w-{x}, g, f)
    labels = set(range(3))
    w = set(range(3, 11))
    g = {e(x,y) for x in labels for y in w} | {e(x,x+1) for x in range(3,11,2)}
    rows, cert = check(labels, w, g, conflicts(labels | w, g))
    assert not cert and not any(rows.values())


if __name__ == "__main__":
    controls()
    print("hosts, propagated incidences, paths, enlarged supports:", trials())
