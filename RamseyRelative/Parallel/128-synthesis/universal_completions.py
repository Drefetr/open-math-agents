"""Small frozen-witness checks for UniversalCompletions."""
from collections import Counter
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets
from recipient_swaps import blockers, extend
from prescribed_completion import clauses

rng = Random(151)
stats = Counter()


def names(t, u, bad):
    out = {}
    for x in t:
        bs = blockers(x, u, bad)
        if bs:
            out[x] = rng.choice(sorted(frozenset.intersection(*bs)))
    return out


def seen(x, s, edges):
    return frozenset(y for y in s if any(e(y, z) in edges for z in x))


def response(x, t, p, d, free, c, bad):
    named = {c[i] for i in d if i in c}
    for b in subsets(p-(free-named)):
        base = (t-d) | b
        if safe(base, bad) and rank(base | x, bad) == len(base):
            return True
    return False


def control():
    edges, r, t = set(), set(), {60}
    for j in (0, 30):
        x = j+20
        r.update(j+i for i in range(0, 8, 2))
        t.update(j+i for i in range(1, 8, 2))
        for i in range(8):
            a, b = j+i, j+(i+1)%8
            edges.update((e(a, b), e(a, x)))
            for tip in ([j+8+i, j+9+i] if i%2 == 0 else [j+16+i//2]):
                (t if i%2 else r).add(tip)
                edges.update((e(a, tip), e(b, tip)))
        edges.update((e(j, j+4), e(j+1, j+5)))
    edges.update((e(0, 30), e(0, 60), e(30, 60)))
    bad = conflicts(r | t | {20, 50}, edges)
    assert safe(r, bad) and safe(t, bad)
    c = names(t, r, bad)
    free = {u for u in r if safe(t | {u}, bad)}
    for j in (0, 30):
        x = j+20
        p, l = seen({x}, r, edges), seen({x}, t, edges)
        assert not p & free
        for u in p:
            bs = blockers(u, t, bad)
            assert len(bs) == 1 and j+(u-j-1)%8 in bs[0]
        for u in l:
            assert frozenset.intersection(*blockers(u, r, bad)) == {u-1}
        assert not clauses(x, r, t, {e(j+i, j+(i+1)%8) for i in range(8)}, edges, bad)
        for d in subsets(l):
            assert response({x}, t, p, d, free, c, bad)
    x = {20, 50}
    assert not response(x, t, seen(x, r, edges), seen(x, t, edges), free, c, bad)
    assert response(x, t, seen(x, r, edges), seen(x, t, edges) | {60}, free, c, bad)


def trial(v, edges):
    bad = conflicts(v, edges)
    cap = rank(v, bad)
    r = rng.choice([s for s in subsets(v) if len(s) == cap and safe(s, bad)])
    t = extend(set(), v-r, bad)
    if rng.random() < .4 and t:
        t = t-{rng.choice(sorted(t))}
    h = max(0, max(len(t-y)-len(extend(y, r, bad)) for y in subsets(t)))
    d = cap-len(t)
    u = r
    while True:
        opts = [(a, b) for z in t for a in blockers(z, u, bad)
                for b in blockers(z, u, bad) if not a & b]
        if not opts:
            break
        a, b = rng.choice(opts)
        u = u-a-b
    assert len(r-u) <= 4*(h+d)
    free = {z for z in u if safe(t | {z}, bad)}
    tests = []
    for x in subsets(v-r-t):
        if not 1 <= len(x) <= 2:
            continue
        p, l = seen(x, u, edges), seen(x, t, edges)
        for drop in subsets(l):
            c = names(t, u, bad)
            stats['patterns'] += 1
            if response(x, t, p, drop, free, c, bad):
                continue
            g = set()
            for s in subsets(p):
                if not 1 <= len(s) <= 2:
                    continue
                ws = [a-s for a in bad if s <= a and a-s <= t-drop]
                if ws:
                    g.update(rng.choice(ws))
            for extra in subsets(t-drop-g):
                for b in subsets(p):
                    if safe((t-drop-extra) | b, bad):
                        assert safe((t-drop) | b, bad)
            tests.append((x, p, drop, c, g))
    rng.shuffle(tests)
    for start in range(len(tests)):
        batch = []
        for x, p, drop, c, g in tests[start:]:
            if any(x & y or seen(x, y, edges) or drop & guards or g & om
                   or any(c.get(z) in q for z in drop)
                   or any(n.get(z) in p for z in om)
                   for y, q, om, n, guards in batch):
                continue
            batch.append((x, p, drop, c, g))
        stats['batches'] += 1
        stats['joint'] += int(len(batch) > 1)
        deleted = set().union(*(i[2] for i in batch))
        named = {z: n[z] for _, _, om, n, _ in batch for z in om if z in n}
        y = t-deleted
        a = extend(y, r, bad) & u
        lost = (a & free)-set(named.values())
        assert safe(t | lost, bad) and len(lost) <= d
        base = y | (a-lost)
        assert len(base) >= cap-h-2*d-len(r-u)
        remove, add = set(), set()
        for x, p, om, n, _ in batch:
            b = base & p
            assert safe((t-om) | b, bad)
            assert b & free <= {n.get(z) for z in om}
            local = seen(x, base, edges)
            best = extend(set(), local | x, bad)
            assert len(best) > len(local)
            remove.update(local-best)
            add.update(best & x)
        result = (base-remove) | add
        assert safe(result, bad) and cap >= len(result) >= len(base)+len(batch)


if __name__ == '__main__':
    control()
    v = frozenset(range(10))
    for _ in range(180):
        edges = set()
        for a in pairs(v):
            if rng.random() < .43 and not any(all(b in edges | {a} for b in pairs(a | z))
                                               for z in pairs(v-a)):
                edges.add(a)
        trial(v, edges)
    assert stats['joint'] > 0
    print('Two-wheel control passed.', dict(stats))
