"""Seven rows on four tops. Degree enumeration and the two-common-point example.
Run with python3 -B four.py. Standard library only.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

ROWS = range(7)
TOPS = (1, 2, 4, 8)
ALL = 15
PAIRS = (3, 5, 6, 9, 10, 12)
TRIPLES = (7, 11, 13, 14)


def systems(degree, remaining, i=0):
    """Place all still missing supports through the smallest remaining row."""
    if i == 7:
        yield ()
        return
    active = [j for j in range(i+1, 7) if remaining[j]]
    for t in range(remaining[i]//2+1):
        # A row of collision degree four has two triples and no pair.
        m = remaining[i] - 2*t
        ordinary = [j for j in active if degree[j] < 4]
        if m and degree[i] == 4:
            continue
        for ps in combinations_with_replacement(ordinary, m):
            for ts in combinations_with_replacement(combinations(active, 2), t):
                front = tuple((i, j) for j in ps) + tuple((i,)+u for u in ts)
                rest = list(remaining)
                for e in front:
                    for j in e[1:]:
                        rest[j] -= len(e)-1
                if any(x < 0 for x in rest[i+1:]):
                    continue
                for tail in systems(degree, rest, i+1):
                    yield front+tail


def quartets(h):
    """Return the required label unions, or None if a quartet already works."""
    needs = set()
    for four in combinations(ROWS, 4):
        pairs = [(j, set(p)) for j, e in enumerate(h)
                 for p in combinations(e, 2) if p[0] in four and p[1] in four]
        if len(pairs) < 2:
            return None
        if len(pairs) == 2 and pairs[0][1].isdisjoint(pairs[1][1]):
            needs.add((pairs[0][0], pairs[1][0]))
    return needs


def shapes(count):
    # Every collision is counted in ten of the 35 quartets.
    for degree in combinations_with_replacement(range(4, -1, -1), 7):
        if sum(degree) < 14 or sum(degree) % 2:
            continue
        seen = set()
        for h in systems(degree, degree):
            count['generated'] += 1
            needs = quartets(h)
            if needs is None:
                continue
            count['quartets'] += 1
            if tuple(sorted(h)) in seen:
                continue
            for p in permutations(ROWS):
                if all(degree[i] == degree[p[i]] for i in ROWS):
                    seen.add(tuple(sorted(tuple(sorted(p[v] for v in e)) for e in h)))
            count['shapes'] += 1
            yield h, needs


def private(tags):
    for i, a in enumerate(tags):
        t = a
        for j, b in enumerate(tags):
            if j != i:
                t &= ~b
        if not t:
            return False
    return True


def labelings(h, needs):
    # Break only the symmetry of the first mask under top permutations.
    def extend(labels):
        j = len(labels)
        if j == len(h):
            yield labels
            return
        options = (7,) if not j else TRIPLES
        if len(h[j]) == 2:
            options += (3,) if not j else PAIRS
        for a in options:
            if any(k == j and labels[i] | a != ALL for i, k in needs):
                continue
            if all(private([b for e, b in zip(h, labels) if z in e]+[a])
                   for z in h[j]):
                yield from extend(labels+(a,))
    yield from extend(())


def spare(h, labels):
    # Store the shared part and a bound on the number of unshared points.
    options = []
    for z in ROWS:
        shared = frozenset(j for j, e in enumerate(h) if z in e)
        missing = ALL
        for j in shared:
            missing &= ~labels[j]
        options.append((shared, missing.bit_count()))

    # A subset of shared points contained in a single top is independent.
    candidates = []
    for k in (2, 3):
        for js in combinations(range(len(h)), k):
            meet, union = ALL, 0
            for j in js:
                meet &= labels[j]
                union |= labels[j]
            if meet and union == ALL and private([labels[j] for j in js]):
                x = frozenset(js)
                candidates.append((x, meet))
                if (x, 0) not in options:
                    options.append((x, 0))

    def bound(b, extra, top):
        return min(3, sum(bool(labels[j] & top) for j in b)+extra)

    for x, meet in candidates:
        others = [r for r in options if x.isdisjoint(r[0])]
        for (y, a), (z, b) in combinations(others, 2):
            common = meet
            for j in y & z:
                common &= ~labels[j]
            for top in TOPS:
                if common & top and 2*len(x)+bound(y, a, top)+bound(z, b, top) <= 9:
                    return True
    return False


def forced_repeat(h, labels):
    # With every shared point saturated, a new representative in a row
    # cannot be used twice elsewhere. See Four.md for the exchange.
    if not all(len(e) == a.bit_count() for e, a in zip(h, labels)):
        return False
    for i, e in enumerate(h):
        if len(e) == 3:
            partners = [labels[j] for z in e for j, f in enumerate(h)
                        if i != j and z in f and len(f) == 3]
            if len(partners) == 3 and len(set(partners)) < 3:
                return True
    return False


def enumerate_rows():
    count = Counter()
    rest = Counter()
    for h, needs in shapes(count):
        labeled = False
        for tags in labelings(h, needs):
            labeled = True
            count['labels'] += 1
            if spare(h, tags):
                count['spare'] += 1
                continue
            assert forced_repeat(h, tags), (h, tags)
            key = (sum(len(e) == 3 for e in h), sum(len(e) == 2 for e in h),
                   len({t for t in tags if t.bit_count() == 3}))
            rest[key] += 1
        count['labeled shapes'] += int(labeled)
    for k in ('generated', 'quartets', 'shapes', 'labeled shapes', 'labels', 'spare'):
        print(k, count[k])
    print('exchange', sorted(rest.items()))
    assert count['shapes'] == 91 and count['labeled shapes'] == 70
    assert count['labels'] == 56079 and count['spare'] == 56055
    assert rest == {(4, 1, 3): 24}


def example():
    from check import add, edge, rank
    g = []
    c, d, x, y = [add(g) for _ in range(4)]
    edge(g, c, d)

    def bipartite(n):
        u = {add(g) for _ in range(n)}
        return u, {add(g, u) for _ in range(n)}

    a, b = bipartite(3), bipartite(4)
    exterior = set(range(2, len(g)))
    tops = [{x, y} | u | v for u in a for v in b]
    leaves = [add(g, {c, x, y} | a[1-i] | b[1-j])
              for i in (0, 1) for j in (0, 1) for _ in range(1 if i == j == 1 else 2)]
    rank(g, 10)

    def independent_sets(vs, chosen):
        yield chosen
        todo = vs.copy()
        while todo:
            v = todo.pop()
            yield from independent_sets(todo-g[v], chosen | {v})

    actual = []
    for w in independent_sets(exterior, set()):
        if len(w) == 9:
            actual.append(w)
        if all(w & k for k in tops):
            assert w & {x, y}
    assert len(actual) == 4 and all(w in actual for w in tops)
    assert all(g[u] & g[v] for k in tops for u, v in combinations(k, 2))
    nmax = 0
    for w in independent_sets(set(range(len(g))), set()):
        if len(w) == 10:
            nmax += 1
            single = [v for v in set(range(len(g)))-w if len(g[v] & w) == 1]
            assert all(u in g[v] for u, v in combinations(single, 2))
    assert (len(g), len(leaves), len(actual), nmax) == (25, 7, 4, 11)
    print('example n, s, k, maxima', len(g), len(leaves), len(actual), nmax)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable Python assertions')
    enumerate_rows()
    example()
