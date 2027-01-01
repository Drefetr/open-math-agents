"""Regression checks for TwoRecordExterior.md (standard library)."""
from itertools import combinations, product
from fractions import Fraction
from math import comb
from random import Random


def subsets(v):
    for i in range(len(v)+1):
        for a in combinations(sorted(v), i):
            yield frozenset(a)


def edges(v):
    return set(combinations(sorted(v), 2))


def forbidden(v, graph):
    ts = [frozenset(t) for t in combinations(sorted(v), 3) if edges(t) <= graph]
    marked = set().union(*(edges(t) for t in ts))
    return ts + [frozenset(e) for e in graph-marked]


def safe(s, f):
    return not any(t <= s for t in f)


def trees(rows):
    # Each point occurs in one or two distinct rows. Count edges with
    # multiplicity, and exclude components having even a single flag.
    unseen = set(range(len(rows)))
    gain = 0
    while unseen:
        comp = {unseen.pop()}
        while True:
            nb = {i for i in unseen if any(rows[i] & rows[j] for j in comp)}
            if not nb:
                break
            comp.update(nb)
            unseen.difference_update(nb)
        points = set().union(*(rows[i] for i in comp))
        counts = [sum(x in rows[i] for i in comp) for x in points]
        assert all(1 <= k <= 2 for k in counts)
        gain += int(1 not in counts and len(counts) == len(comp)-1)
    return gain


def check_selection(records, s, f, unit):
    supports = []
    options = []
    for rec in records:
        opts = [a for a in subsets(rec) if a and a != rec and
                (not unit or len(a) == 1)]
        options.append(opts)
        projections = set()
        for a in opts:
            blocks = [t & s for t in f if t <= a | s and t & a]
            assert all(blocks)
            for choice in product(*blocks):
                projections.add((len(a), frozenset(choice)))
        supports.append(projections)
    ids = set(range(len(records)))
    direct = {j: -100 for j in subsets(ids)}
    for j in direct:
        for active in product(*(options[i] for i in j)):
            a = frozenset().union(*active)
            for kept in subsets(s):
                if safe(a | kept, f):
                    direct[j] = max(direct[j], len(a)+len(kept)-len(s))
    calc = {j: -100 for j in direct}
    for pattern in product(*supports):
        sizes, rows = zip(*pattern)
        score = {}
        for j in direct:
            score[j] = sum(sizes[i] for i in j)-len(
                frozenset().union(*(rows[i] for i in j)))
            calc[j] = max(calc[j], score[j])
        if unit:
            assert trees(rows) == max(score.values())
    assert calc == direct
    # Greedy maximal packing of small improving groups.
    used = set()
    count = 0
    for j in direct:
        if len(j) <= 2 and direct[j] > 0 and not used & j:
            used.update(j)
            count += 1
    assert count <= max(direct.values())
    assert all(direct[j] <= 0 for j in direct if len(j) <= 2 and not used & j)


def test_charges():
    rng = Random(128)
    for n in range(6, 13):
        # Record adjacency and lists of distinct records touched per
        # point. Only the degree and list-size bounds enter the averages.
        c = 4
        ids = set(range(n))
        links = {e for e in edges(ids) if rng.random() < .35}
        users = [set(rng.sample(sorted(ids), c)) for _ in range(30)]
        for b in range(1, n//2+1):
            pairs = points = 0
            for batch in combinations(sorted(ids), 2*b):
                pairs += len(edges(batch) & links)
                points += sum(len(set(batch) & a) >= 3 for a in users)
            trials = comb(n, 2*b)
            assert Fraction(pairs, trials) <= comb(2*b, 2)*Fraction(3*c, n-1)
            assert Fraction(points, trials) <= len(users)*comb(c, 3)*Fraction(2*b, n)**3
    print("Sampling charges passed")


def test_actual():
    rng = Random(151)
    records = [{0, 1}, {2, 3, 4}, {5, 6}]
    exterior = {7, 8, 9, 10}
    v = set(range(11))
    samples = 0
    for _ in range(28):
        g = set().union(*(edges(r) for r in records))
        g.update(e for e in edges(exterior) if rng.random() < .45)
        for x in sorted(exterior):
            for r in rng.sample(records, 2):
                for y in rng.sample(sorted(r), rng.randint(1, len(r)-1)):
                    g.add((y, x))
        if any(edges(k) <= g for k in combinations(v, 4)):
            continue
        f = forbidden(v, g)
        assert all(r in f for r in records)
        intrinsic = forbidden(exterior, g & edges(exterior))
        for s in subsets(exterior):
            if safe(s, intrinsic):
                for unit in (False, True):
                    check_selection(records, s, f, unit)
                    samples += 1
    assert samples
    print(samples, "intrinsic selection/option checks")


def path(h):
    # The first 2h integers name endpoints in matched pairs.
    records = [{2*i, 2*i+1} for i in range(h)]
    g = set().union(*(edges(r) for r in records))
    rows = {}
    sides = []
    for bit in (0, 1):
        first = 2*h+bit*(2*h-1)
        for i in range(h-1):
            rows[first+i] = {2*i+bit, 2*(i+1)+bit}
        for i in range(h):
            rows[first+h-1+i] = {2*i+1-bit}
        sides.append(set(range(first, first+2*h-1)))
    for x, ns in rows.items():
        g.update((y, x) for y in ns)
    left, right = sides
    g.update((x, y) for x in left for y in right if rows[x].isdisjoint(rows[y]))
    assert not any(edges(t) <= g for t in combinations(range(6*h-2), 3))
    for bit, side in enumerate(sides):
        winners = []
        for pattern in product((-1, 0, 1), repeat=h):
            taken = {2*i+j for i, j in enumerate(pattern) if j != -1}
            lost = {x for x in side if rows[x] & taken}
            if len(taken) > len(lost):
                assert len(taken) == len(lost)+1
                winners.append(pattern)
        assert winners == [(bit,)*h]
    for x, y in product(left, right):
        if (x, y) not in g:
            assert len({z % 2 for z in rows[x] | rows[y]}) == 1
    assert max(sum((x, y) not in g for x in left) for y in right) <= 2
    assert max(sum((x, y) not in g for y in right) for x in left) <= 2


if __name__ == "__main__":
    test_charges()
    test_actual()
    for length in range(4, 10):
        path(length)
    print("Both forced path policies passed through length nine")
