"""RecordSplits finite tests, standard library only."""
from itertools import combinations, product
from functools import lru_cache
from random import Random
from seed_payment import conflicts, subsets

rng = Random(151)


def e(x, y):
    assert x != y
    return frozenset((x, y))


def pairs(s):
    return (e(x, y) for x, y in combinations(s, 2))


def safe(s, f):
    return not any(a <= s for a in f)


def rank(v, f):
    @lru_cache(None)
    def solve(s):
        a = next((a for a in f if a <= s), None)
        return len(s) if a is None else max(solve(s-{x}) for x in a)
    return solve(frozenset(v))


def groups(m):
    # Path u x y v. Sites L0 L1 R0 F R1.
    return ([(4*i, 4*i+2) for i in range(m)],
            [(4*i+1, 4*i+3) for i in range(m)])


def install(m, g):
    a, b = groups(m)
    edges = {e((i, j), (i, (j+1)%5)) for i in range(m) for j in range(5)}
    reach = []
    for j in range(m):
        d = {j}
        while True:
            hit = {x for row in a for x in row if any(
                e(x, y) in g for k in d for y in b[k])}
            new = {i for i in range(m) if set(a[i]) <= hit}-d
            if not new:
                break
            d.update(new)
        reach.append(d)
        for i in range(m):
            for r in (2, 4):
                if i in d or hit.intersection(a[i]):
                    edges.add(e((j, r), (i, 3)))
                if i not in d:
                    for t in range(2):
                        if a[i][t] in hit:
                            edges.add(e((j, r), (i, t)))
    assert conflicts(set(product(range(m), range(5))), edges) == edges
    return edges, reach


def decoding():
    # Every local independent pattern, including switches on long chains.
    opts = [s for s in subsets(set(range(5)))
            if all((j+1)%5 not in s for j in s)]
    count = 0
    for m in (2, 3, 4, 6):
        a, b = groups(m)
        for trial in range(12):
            g = {e(4*i+j, 4*i+j+1) for i in range(m) for j in range(3)}
            for i, j in product(range(m), repeat=2):
                if i == j:
                    continue
                for x, y in product(a[i], b[j]):
                    if (trial == 0 and i == j+1) or (trial and rng.random() < .23):
                        g.add(e(x, y))
            f, d = install(m, g)
            if not trial:
                assert d[0] == set(range(m))
            choices = (product(opts, repeat=m) if m <= 3 else
                       (rng.choices(opts, k=m) for _ in range(300)))
            for opt in choices:
                sites = {(i, j) for i in range(m) for j in opt[i]}
                if not safe(sites, f):
                    continue
                roots = {i for i in range(m) if opt[i] & {2, 4}}
                switched = set().union(*(d[j] for j in roots))
                take = set()
                for i, s in enumerate(opt):
                    if i in roots:
                        take.update(b[i][:len(s)])
                    elif i in switched:
                        assert s <= {0, 1} and len(s) <= 1
                        if s:
                            take.add(rng.choice(b[i]))
                    elif 3 in s:
                        take.update(a[i][:len(s)])
                    else:
                        take.update(a[i][j] for j in s)
                assert len(take) == len(sites) and safe(take, g)
                count += 1
    return count


def contact_test(v, g, m, adaptive=False):
    a, b = groups(m)
    p = set(range(4*m))
    w = v-p
    f = conflicts(v, g)
    site, reach = install(m, g)
    rows, obs = {}, set()
    for shore in (a, b):
        side = set().union(*shore)
        assert safe(side, f)
        obs.update(c & w for c in f if len(c & side) == 2 and len(c & w) == 1)
    for i in range(m):
        r = set(b[i]) if adaptive else set(b[i]) | {b[k][0] for k in reach[i]-{i}}
        for j, req in enumerate(({a[i][0]}, {a[i][1]}, r, set(a[i]), r)):
            row = {y for y in w if any(e(x, y) in g for x in req)}
            rows[i, j] = row
            obs.update(c for c in f if c <= row)
            bare = {y for y in row if any(e(x, y) in f for x in req)}
            obs.update(c for c in g if c <= row and c & bare)
    if adaptive:
        obs = {c for row in rows.values() for c in f if c <= row}
        for s in subsets(w):
            if len(s) > 4 or not safe(s, f):
                continue
            def passes(row):
                edges = [c for c in g if c <= row]
                isolates = row-set().union(*edges)
                return not (s & isolates) and safe(s, edges)
            avail = {x for x in p if safe(s | {x}, f)}
            passed = {i for i in rows if passes(rows[i])}
            if any(not safe(s | (avail & set().union(*side)), f) for side in (a, b)):
                obs.add(s)
            for i, j in passed:
                req = ({a[i][0]}, {a[i][1]}, set(b[i]), set(a[i]), set(b[i]))[j]
                if not req <= avail:
                    obs.add(s)
                if j in (2, 4):
                    for k in reach[i]-{i}:
                        if any((k, t) in passed for t in range(2)) and not avail.intersection(b[k]):
                            obs.add(s)
    for i, j in site:
        obs.update(frozenset({x}) for x in rows[i] & rows[j])
    assert all(1 <= len(c) <= 3+adaptive and c <= w for c in obs)
    z = next(t for t in subsets(w) if all(c & t for c in obs))
    out = (w-z) | set(rows)
    new = site | {c for c in g if c <= w-z} | {
        e(s, x) for s in rows for x in rows[s]-z}
    fo = conflicts(out, new)
    assert site <= fo and len(out) == len(v)+m-len(z)
    assert rank(out, fo) <= rank(v, f)
    return len(z)


def hosts():
    a, b = groups(2)
    cases = paid = 0
    for _ in range(120):
        v = set(range(13))
        g = {e(4*i+j, 4*i+j+1) for i in range(2) for j in range(3)}
        g.update(c for c in pairs(v) if rng.random() < .19)
        try:
            f = conflicts(v, g)
        except AssertionError:  # four-clique
            continue
        if not all(safe(set().union(*shore), f) for shore in (a, b)):
            continue
        paid += contact_test(v, g, 2) > 0
        contact_test(v, g, 2, True)
        cases += 1
    assert 0 < paid <= cases
    return cases, paid


def family(m):
    a, b = groups(m)
    g = {e(x, y) for i, j in product(range(m), repeat=2)
         for x, y in product(a[i], b[j]) if x != a[i][0] or y != b[j][1]}
    common = 4*m
    g.update(e(common, x) for x, _ in b)
    v = set(range(common+1))
    for x in [x for row in a for x in row] + [z for _, z in b]:
        g.add(e(x, len(v)))
        v.add(len(v))
    top = set(range(0, common, 4)) | set(range(3, common, 4))
    for x in sorted(v-set(range(common))):
        g.add(e(x, len(v)))
        top.add(len(v))
        v.add(len(v))
    assert safe(top, g) and len(v) == 2*len(top)
    for i in range(m):
        for row in (a[i], b[i]):
            overlap = {y for y in v-set(a[i])-set(b[i])
                       if all(e(x, y) in g for x in row)}
            assert len(overlap) >= m-1
    assert not contact_test(v, g, m)
    assert not contact_test(v, g, m, True)


if __name__ == "__main__":
    print("joint decodings", decoding())
    print("mixed hosts and positive payments", hosts())
    family(2)
    print("joint separation passed")
