"""Checks for TipExchanges.md. Run with python -B tip_exchanges.py."""
from itertools import combinations
from random import Random
from seed_payment import conflicts, subsets


def safe(t, f):
    return not any(e <= t for e in f)


def cover(f):
    return min((s for s in subsets(frozenset().union(*f))
                if all(e & s for e in f)), key=len)


def project(f, q, t):
    return {e-q for e in f if e & q and e <= t | q}


def local(tips, e, r, f):
    if not tips or any(x <= tips for x in r | f):
        return False
    return len(cover({e} | {x-tips for x in r | f if x & tips})) <= len(tips)


def check(v, edges, j, k, original):
    maxcap = max(len(t) for t in subsets(v) if safe(t, original))
    w = v-j-k
    f = conflicts(w, edges)
    selections = [s for s in subsets(w) if safe(s, f)]
    records = {e-j for e in original if e <= w | j and e & j}
    rank = max(len(s) for s in subsets(v-j) if safe(s | j, original))
    r = records.copy()
    applied = 0
    for e in sorted(records, key=lambda a: sorted(a)):
        z = frozenset(x for x in w-e if e | {x} in f)
        for q in subsets(z):
            if not safe(q, edges) or not local(q, e, r, f):
                continue
            for t in selections:
                if e <= t:
                    assert not q & t
                    b = cover({e} | project(r | f, q, w))
                    u = (t-b) | q
                    assert len(u) >= len(t) and u in selections and not e <= u
                    assert all(x <= t for x in r if x <= u)
            applied += 1
            r.remove(e)
            break

    nonempty = simultaneous = 0
    for d in subsets(w):
        fd = conflicts(w-d, edges)
        rd = {e for e in r if not e & d and safe(e, fd)}
        s = max((a for a in subsets(w-d) if safe(a, fd)), key=len)
        assert len(s) <= rank+len(cover(rd))
        active = {e for e in r if e <= s}
        assert active <= rd
        eligible = [a for a in selections if len(a) >= len(s)
                    and all(e in active for e in r if e <= a)]
        def key(a):
            return sum(e <= a for e in r), -len(a)
        optimum = key(min(eligible, key=key))
        t = next(a for a in eligible if key(a) == optimum and safe(a, records-r))
        selected = {e for e in r if e <= t}
        assert len(cover(selected)) >= len(t)-rank
        crossing = {e for e in original if e <= j | t}
        assert all(e & j and e-j in selected for e in crossing)
        assert len(cover(crossing)) >= len(j)+len(t)-maxcap
        nonempty += bool(selected)
        for e in selected:
            for q in subsets(w-t):
                if not safe(q, edges | r):
                    continue
                assert len(cover({e} | project(f | r, q, t))) > len(q)
                simultaneous += len(q) > 1
    return applied, nonempty, simultaneous


def sample():
    rng = Random(151)
    counts = [0]*3
    for _ in range(180):
        v = frozenset(range(7))
        edges = {frozenset(e) for e in combinations(v, 2) if rng.random() < .43}
        try:
            f = conflicts(v, edges)
        except AssertionError:
            continue
        j = rng.choice([s for s in subsets(v) if s and safe(s, f)])
        k = frozenset(x for x in v-j if rng.random() < .12)
        counts = [a+b for a, b in zip(counts, check(v, edges, j, k, f))]
    assert all(counts)
    print("local erasures, selected obstructions, group checks:", *counts)


def block(a, t, q):
    base = frozenset(range(2*a))
    tips = frozenset(range(2*a, 2*a+t))
    j = frozenset(range(2*a+t, 2*a+t+q))
    v = base | tips | j
    pairs = {frozenset((x, y)) for x in range(a) for y in range(a, 2*a)}
    edges = pairs | {frozenset((x, y)) for x in base for y in tips | j}
    assert all(len(e) == 3 for e in conflicts(v, edges))
    w = v-j
    f = conflicts(w, edges)
    assert safe(base, f)
    cost = min(len(d) for d in subsets(w)
               if all(e & d or e in conflicts(w-d, edges) for e in pairs))
    assert cost == min(a, t)
    if a == t:
        for e in pairs:
            assert local(tips, e, pairs, f)
            for x in e:
                for z in tips:
                    assert not safe((base-{x}) | {z}, f)
        u = w-{min(tips)}
        smaller = conflicts(u, edges)
        assert safe(base, smaller)
        assert max(len(s) for s in subsets(u) if safe(s, smaller | pairs)) == 2*a-1
    else:
        assert len(cover(pairs)) == a
        assert conflicts(base, edges) == pairs
    return v, edges, j, tips


def joined():
    v, e, j, _ = block(2, 2, 2)
    u, f, jj, d = block(3, 1, 2)
    rename = dict(zip(sorted(jj), sorted(j)))
    def move(s):
        return frozenset(rename.get(x, x+len(v)) for x in s)
    vertices = v | move(u)
    edges = e | {move(x) for x in f}
    d = move(d)
    for k, expected in [(set(), 10), (j, 10), (d, 10), (d | j, 7)]:
        forbidden = conflicts(vertices-k, edges)
        assert max(len(t) for t in subsets(vertices-k) if safe(t, forbidden)) == expected
    block(3, 3, 2)
    print("joined ranks 10, 10, 10, 7 and final deletion reuse verified")


if __name__ == "__main__":
    sample()
    joined()
