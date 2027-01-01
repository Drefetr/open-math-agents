"""Finite checks of SharedOmissionChains. Original conflict lists throughout."""
from collections import Counter
from itertools import combinations, product
from math import sqrt
from random import Random
from record_splits import conflicts, pairs, e, rank, safe, subsets
from recipient_swaps import blockers, extend
from shared_tips import union

rng = Random(151)
stats = Counter()


def crossing(req, bad, r, q):
    active = union(req) | r
    return {w for w in bad if w <= active and not w & q
            and sum(bool(w & y) for y in req) >= 2}


def test(req, bad, r, q):
    count = Counter(x for y in req for x in r if blockers(x, y, bad))
    forced = frozenset(count)
    return count, crossing(req, bad, r, q | forced)


def chains(m):
    # a_i,b_i are consecutive. Then y,v and z_0 through z_m.
    y, v = 2*m+2, 2*m+3
    z = [v+1+i for i in range(m+1)]
    p = z[-1]+1
    r = frozenset(z) | {p+i for i in range(v+1)}
    a, b = frozenset(range(y)), frozenset((y, v))
    tri = [(2*i, 2*i+1, z[i]) for i in range(m+1)] + [(y, v, z[0])]
    tri += [(2*i, y, z[j]) for i in range(m) for j in (i, i+1)]
    bare = {e(i, p+i) for i in a | b}
    edges = bare | union(pairs(w) for w in tri)
    bad = conflicts(r | a | b, edges)
    assert bad == bare | {frozenset(w) for w in tri}
    assert safe(r, bad) and safe(a | b, bad)
    # Private disjoint bare edges give the upper bound |r|.
    assert len(bare) == len(a | b) and len(union(bare)) == 2*len(bare)
    for i in range(m+1):
        req = (frozenset(range(2*i+2)), b)
        count, left = test(req, bad, r, set())
        assert count[z[0]] == 2
        assert left == ({frozenset((2*i, y, z[i+1]))} if i < m else set())
        stats['activation steps'] += 1
    if m <= 4:
        for s in subsets(a):
            count, left = test((s, b), bad, r, set())
            if count[z[0]] == 2:
                assert bool(left) == (s != a)
                stats['arbitrary additions'] += 1


def batch(r, banks, bad, q, witnesses, limits):
    cross = crossing(banks, bad, r, q)
    drawn = {xy for w in cross for xy in pairs(w-r)
             if not any(xy <= t for t in banks)}
    loads = Counter(x for req, cover in witnesses.values() for x in union(req))
    b = max((len(union(req)) for req, cover in witnesses.values()), default=0)
    by_interval = [[] for _ in range(b+1)]
    for x, (req, cover) in witnesses.items():
        i = next(i for i in range(b+1) if not any(
            limits[i] < loads[u] <= limits[i+1] for u in union(req)))
        by_interval[i].append(x)
    d = sum(max(len(r)-len(y)-len(extend(y, r, bad)) for y in subsets(t)) for t in banks)
    for i, tests in enumerate(by_interval):
        if not tests:
            continue
        heavy = {x for x in loads if loads[x] > limits[i+1]}
        assert len(heavy) <= b*len(r)/limits[i+1]
        uses = {x:union(witnesses[x][0])-heavy-q for x in tests}
        assert all(loads[u] <= limits[i] for x in tests for u in uses[x])
        clashes = {e(x, y) for x, y in combinations(tests, 2)
                   if any(e(a, c) in drawn for a in uses[x] for c in uses[y] if a != c)}
        assert len(clashes) <= limits[i]**2*len(drawn)
        s = d+len(q)+b*len(r)/limits[i+1]
        assert len(tests) <= s+limits[i]*sqrt(2*s*len(drawn))
        for fam in subsets(tests):
            if not fam or not safe(fam, clashes):
                continue
            req = [union(witnesses[x][0][j] for x in fam) for j in range(len(banks))]
            omissions = [r-extend(y, r, bad) for y in req]
            cover = union(witnesses[x][1] for x in fam)
            row = ((r-union(omissions)) | union(req))-q-heavy-cover
            assert safe(row, bad)
            assert len(r) >= len(row) >= len(r)+len(fam)-d-len(q)-len(heavy)
            stats['insertions'] += 1
            stats['joint'] += int(len(fam) > 1)
            stats['heavy deletions'] += len(heavy & union(req))


def trial(v, edges):
    bad = conflicts(v, edges)
    c = rank(v, bad)
    r = rng.choice([s for s in subsets(v) if len(s) == c and safe(s, bad)])
    banks, remaining = [], v-r
    while remaining:
        t = extend(set(), remaining, bad)
        banks.append(t)
        remaining -= t
    q = {x for x in v if rng.random() < .08}
    witnesses = {}
    for req in product(*(subsets(t) for t in banks)):
        count, left = test(req, bad, r, q)
        if max(count.values(), default=0) < 2:
            continue
        cover = next(s for s in subsets(union(left)) if all(w & s for w in left))
        for x, n in count.items():
            if len(cover) < n-1:
                witnesses[x] = (req, cover)
                stats['failed tests'] += 1
    batch(r, banks, bad, q, witnesses, range(1, 20))


if __name__ == '__main__':
    for m in (1, 2, 3, 4, 9, 20):
        chains(m)
    v = frozenset(range(10))
    for _ in range(180):
        edges = set()
        for a in pairs(v):
            if rng.random() < .43 and not any(all(b in edges | {a} for b in pairs(a | z))
                                               for z in pairs(v-a)):
                edges.add(a)
        trial(v, edges)
    # Repeated requests at the first source force a load cut.
    r = frozenset(range(4))
    banks = [frozenset([4]), frozenset([5])]
    bad = conflicts(r | union(banks), {e(x, y) for x in r for y in (4, 5)})
    batch(r, banks, bad, set(), {x:(banks, set()) for x in r}, range(1, 8))
    assert stats['joint'] and stats['heavy deletions']
    print(dict(stats))
