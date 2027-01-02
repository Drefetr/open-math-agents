"""Small regressions for FarSchedules.md. Run with assertions enabled."""
from collections import Counter
from itertools import combinations, permutations, product
from cut_rewiring import edge, powers
from distance_recovery import metric, glue
from three_vetoes import neighbours


def price(v, e, pairs):
    protected = set().union(*map(set, pairs))
    records = []

    def paths(x, y, length):
        for k in range(length):
            for mid in permutations(v-{x, y}, k):
                if all(edge(i, j) in e for i, j in zip((x,)+mid, mid+(y,))):
                    records.append(set(mid)-protected)

    for a, b in pairs:
        paths(a, b, 3)
    for p, q in combinations(pairs, 2):
        for (a, b), (c, d) in product(permutations(p), permutations(q)):
            if edge(a, c) in e:
                paths(b, d, 2)
    for p, q, r in combinations(pairs, 3):
        for (a, b), (c, d), (f, g) in product(*map(permutations, (p, q, r))):
            if {edge(b, c), edge(d, f), edge(g, a)} <= e:
                records.append(set())
    return min((len(y) for y in powers(v-protected) if all(y & r for r in records)),
               default=float('inf'))


def run(v, e, order, verify=False):
    for a, b in order:
        if metric(v, e)[a, b] < 4:
            return False
        if verify:
            v, e = glue(v, e, a, b)
        else:
            z = max(v)+1
            v = v | {z}
            e = e | {edge(a, b)} | {edge(z, t) for t in neighbours(e, a) | neighbours(e, b)}
    return True


def compare(v, e, pairs):
    protected = set().union(*map(set, pairs))
    bill = float('inf')
    for y in powers(v-protected):
        kept = {p for p in e if not y & p}
        outcomes = {run(v-y, kept, order) for order in permutations(pairs)}
        assert len(outcomes) == 1
        if True in outcomes:
            bill = min(bill, len(y))
    assert bill == price(v, e, pairs)
    return bill


def schedules():
    pairs = [(0, 1), (2, 3), (4, 5)]
    triangle = {edge(1, 2), edge(3, 4), edge(5, 0)}
    assert all(compare(set(range(6)), triangle, p) == 0 for p in combinations(pairs, 2))
    assert compare(set(range(6)), triangle, pairs) == float('inf')
    path = {edge(0, 2), edge(2, 4)}
    for order in permutations(pairs):
        assert run(set(range(6)), path, order, True)
    bills = Counter()
    for mask in powers({edge(1, 6), edge(3, 6), edge(3, 7), edge(5, 7), edge(6, 7)}):
        bills[compare(set(range(8)), path | set(mask), pairs)] += 1
    assert set(bills) == {0, 1, 2}
    return bills


def target_paths():
    # 0 and 2 are adjacent chosen points, 1 and 3 their assigned targets.
    # 4 supplies a shortcut to 1 through 5. Target 6 sees 2 but is harmless.
    v = set(range(8))
    e = {edge(0, 2), edge(0, 4), edge(4, 5), edge(1, 5),
         edge(2, 6), edge(3, 7)}
    pairs = [(0, 1), (2, 3)]
    targets = {1, 3, 4, 6}
    r = v-targets
    dist = metric(r, {p for p in e if p <= r})
    for x, j in pairs:
        assert all(dist[x, u] >= 3 for u in neighbours(e, j))
    assert all(not run(v, e, order) for order in permutations(pairs))
    z = {k for k in {4, 6} for x, j in pairs if edge(x, k) in e
         and neighbours(e, j) & neighbours(e, k) & r}
    assert z == {4}
    for order in permutations(pairs):
        assert run(v-z, {p for p in e if not z & p}, order, True)


def injections(lists, bad):
    t = len(lists)
    margin = min(map(len, lists))-t+1
    degree = Counter(i for p in bad for i in p)
    assert margin >= max(1, 4*max(degree.values(), default=0))
    ways = 0
    counts = Counter()
    for cols in product(*lists):
        if len(set(cols)) < t:
            continue
        cells = set(enumerate(cols))
        if any(p <= cells for p in bad):
            continue
        ways += 1
        counts.update(cells)
    assert ways and margin*max(counts.values()) <= 2*ways
    return ways


def check_lists():
    lists = [set(range(6)), set(range(1, 7)), {0, 1, 2, 3, 6, 7}]
    bad = {edge((0, j), (1, j+1)) for j in range(3)}
    bad.update(edge((1, j+4), (2, j)) for j in range(3))
    bad.update(edge((0, j+3), (2, k)) for j, k in enumerate((6, 7, 3)))
    counts = []
    for row in range(3):
        for col in lists[row]:
            other = [i for i in range(3) if i != row]
            reduced = {frozenset((other.index(i), j) for i, j in p) for p in bad
                       if all(i != row and j != col for i, j in p)}
            counts.append(injections([lists[i]-{col} for i in other], reduced))
    return injections(lists, bad), min(counts), max(counts)


if __name__ == '__main__':
    target_paths()
    print('Minimum deletion bills:', schedules())
    print('Full count and conditional count range:', check_lists())
