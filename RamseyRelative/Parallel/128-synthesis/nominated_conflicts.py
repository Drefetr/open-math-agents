"""Finite return and projection checks, independent of Ramsey tables."""
from collections import Counter
from itertools import product
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets, rank

rng = Random(151)
counts = Counter()


def rows(p, w, bad):
    u = {i: {} for i in p}
    for c in bad:
        if not c <= p | w or not c & p:
            continue
        left, right = c & p, c & w
        assert right
        if len(right) == 1:
            i, x = rng.choice(sorted(left)), next(iter(right))
            u[i][x] = right
            counts["singleton" if len(left) == 1 else "two pivots"] += 1
        else:
            options = [d for d in bad if right < d and d <= w]
            if options:
                i, x = next(iter(left)), rng.choice(sorted(right))
                u[i][x] = rng.choice(options)
                counts["diamond"] += 1
    assert all(safe(set(d), bad) for d in u.values())
    return u


def nominated(u, a):
    return set().union(*(u[i].keys() for i in a))


def pack(v, g, p, exempt):
    bad = conflicts(v, g)
    assert safe(p, bad)
    cap = rank(v, bad)
    w = v-p
    spent, used = set(), set()
    while True:
        u = rows(p, w, bad)
        records = []
        projected = set()
        for c in bad:
            if not c <= w:
                continue
            points = sorted(c)
            lists = [[i for i in p if x in u[i]] for x in points]
            for assignment in product(*lists):
                pair = rng.choice(list(pairs(set(assignment))))
                projected.add(pair)
                support = set().union(*(u[i][x] for i, x in zip(assignment, points)))
                assert c <= support <= w and len(support) <= 9
                if pair not in exempt | used:
                    records.append((pair, support, c))
        for a in subsets(p):
            bill = nominated(u, a)
            if safe(a, projected):
                assert safe(bill, bad)
            rest = w-bill
            intrinsic = conflicts(rest, g)
            for s in subsets(rest):
                if safe(s, intrinsic):
                    assert safe(a | s, bad)
                    assert len(a | s) <= cap
                    counts["returns"] += 1
        if not records:
            assert projected <= used | exempt
            for a in subsets(p):
                if safe(a, used | exempt):
                    assert safe(nominated(u, a), bad)
            break
        pair, support, c = rng.choice(records)
        assert not support & spent and pair not in used | exempt
        counts["cliques"] += 1
        counts["extra evidence"] += int(support != c)
        counts["triangles"] += int(len(c) == 3)
        spent.update(support)
        used.add(pair)
        w -= support
    return used


def controls():
    # Direct diamonds for every pair, no projected conflict.
    p = set(range(3))
    g = set()
    for j, pair in enumerate(pairs(p)):
        x = 3 + 3*j
        g.update(pairs([x, x+1, x+2]))
        g.update(e(i,y) for i in pair for y in [x, x+1])
    assert not pack(set(range(12)), g, p, set())
    # Two diamonds with every pair of possible nominated ends joined
    # would form a K4. Instead use three separate bare spokes on a triangle.
    g = set(pairs([3,4,5])) | {e(i,i+3) for i in p}
    assert len(pack(set(range(6)), g, p, set())) == 1
    # A bare edge between the nominated ends can require off-edge support.
    g = set(pairs([2,3,4])) | {e(0,2), e(0,3), e(2,5), e(1,5)}
    for _ in range(20):
        pack(set(range(6)), g, {0,1}, set())


def balance(v, g, p, limit):
    bad = conflicts(v, g)
    w = v-p
    used, load, records = set(), Counter(), []
    while True:
        available = {i for i in p if load[i] < limit}
        u = rows(available, w, bad)
        pool = []
        for c in bad:
            if not c <= w:
                continue
            points = sorted(c)
            for assignment in product(*[[i for i in available if x in u[i]]
                                         for x in points]):
                pair = rng.choice(list(pairs(set(assignment))))
                if pair in used:
                    continue
                support = set().union(*(u[i][x] for i,x in zip(assignment, points)))
                owners = set(assignment)
                for i,x in zip(assignment, points):
                    if len(u[i][x]) == 1 and e(i,x) not in bad:
                        owners.add(next(j for j in available-{i}
                                        if frozenset((i,j,x)) in bad))
                i,j = pair
                x,y = (points[assignment.index(k)] for k in (i,j))
                pool.append((pair, support, owners, {i,y}, {j,x}))
        if not pool:
            break
        pair, support, owners, a, b = rng.choice(pool)
        load.update(owners)
        assert max(load.values()) <= limit
        used.add(pair)
        w -= support
        records.append((support, owners, a, b))
    clash = set()
    for i,j in pairs(range(len(records))):
        s,l,_,_ = records[i]
        t,r,_,_ = records[j]
        assert not s & t
        if l & r or any(e(x,y) in g for x in s for y in t | r) or any(
                e(x,y) in g for x in t for y in l):
            clash.add(e(i,j))
    for js in subsets(range(len(records))):
        if not safe(js, clash):
            continue
        a,b = (set().union(*(records[j][k] for j in js)) for k in (2,3))
        assert len(a) == len(b) == 2*len(js) and not a & b
        assert safe(a,bad) and safe(b,bad)
        counts["joint splits"] += int(len(js) >= 2)


def separated():
    p = set(range(8))
    g = set()
    for i in range(4):
        j = 2*i
        g.update([e(j, j+8), e(j+8, j+9), e(j+9,j+1)])
    # Marked pivot-pivot contacts can remain across different records.
    g.update([e(0,3), e(0,16), e(3,16)])
    for _ in range(6):
        balance(set(range(17)), g, p, 1)


def trials():
    for _ in range(150):
        v = set(range(11))
        g = {c for c in pairs(v) if rng.random() < .28}
        try:
            bad = conflicts(v, g)
        except AssertionError:
            continue
        p = set()
        for i in rng.sample(sorted(v), len(v)):
            if safe(p | {i}, bad):
                p.add(i)
            if len(p) == 4:
                break
        exempt = {c for c in pairs(p) if rng.random() < .2}
        pack(v, g, p, exempt)
        balance(v, g, p, rng.choice([1,2]))
        counts["hosts"] += 1


if __name__ == "__main__":
    controls()
    separated()
    trials()
    assert counts["joint splits"] > 0
    assert all(counts[k] for k in ("diamond", "two pivots", "extra evidence",
                                   "cliques", "triangles", "returns"))
    print(counts)
