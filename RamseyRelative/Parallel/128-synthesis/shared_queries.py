"""SharedQueries regressions. Only the standard library is needed."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def path(tree, bits, flip=None):
    node, requests = 1, {}
    while node in tree:
        f = tree[node]
        assert f not in requests
        requests[f] = bits[f] ^ (f == flip)
        node = 2*node + requests[f]
    return node, requests


def options(tree, node=1, prefix=None):
    if prefix is None:
        prefix = {}
    if node not in tree:
        return [(node, prefix, Q(1, 2**len(prefix)))]
    f = tree[node]
    assert f not in prefix
    return [v for bit in range(2)
            for v in options(tree, 2*node+bit, prefix | {f: bit})]


def moment(a, b, keep, multiplicity):
    first = second = 0
    for (_, x, p), (_, y, q) in product(options(a), options(b)):
        s = len(keep & x.keys() & y.keys())
        first += s*p*q
        second += s*s*p*q
    assert second <= (1+6*multiplicity)*first


def matching_test(trees):
    # Maximal capacity assignment from the proof, with exact weights.
    opts = {(i, v): (x, p) for i, tree in enumerate(trees)
            for v, x, p in options(tree)}
    rem = {v: p for v, (x, p) in opts.items()}
    total = 0
    for a, b in combinations(opts, 2):
        if a[0] == b[0] or not rem[a] or not rem[b]:
            continue
        x, p = opts[a]
        y, q = opts[b]
        if x.keys() & y.keys():
            inc = min(rem[a], rem[b], p*q)
            rem[a] -= inc
            rem[b] -= inc
            total += inc
    assert total >= Q(len(trees), 112)


def coupling(trees, old):
    # Two fresh private bits per tree, with some labels already exposed.
    dist, direct = Counter(), Counter()
    labels = set().union(*(set(t.values()) for t in trees))-old.keys()
    for draw in product(range(2), repeat=2*len(trees)):
        seen, actual, untouched = old.copy(), [], []
        for i, tree in enumerate(trees):
            node, hit = 1, False
            for j in range(2):
                f = tree[node]
                hit |= f in seen
                node = 2*node+seen.setdefault(f, draw[2*i+j])
            actual.append(node)
            if not hit:
                root = tree[1]
                priv = {root, tree[2+draw[2*i]]}
                assert all(not priv & s for s in untouched)
                untouched.append(priv)
        dist[tuple(actual)] += Q(1, 2**len(draw))
    for bits in product(range(2), repeat=len(labels)):
        orient = old | dict(zip(labels, bits))
        direct[tuple(path(t, orient)[0] for t in trees)] += Q(1, 2**len(labels))
    assert dist == direct


def audit(trees, bits, active, rng):
    bins, base = defaultdict(list), {}
    for i, tree in enumerate(trees):
        base[i] = path(tree, bits)
        for f in base[i][1]:
            bins[f].append(i)
    selected, used = [], set()
    for f in active:
        group = bins[f]
        for i, j in zip(group[::2], group[1::2]):
            paths = [(a, v, x) for a in (i, j)
                     for v, x in (base[a], path(trees[a], bits, f))]
            if any((x.keys() & active) != {f} for a, v, x in paths):
                continue
            assert not {i, j} & used
            used.update([i, j])
            selected.append((f, paths))
    # Sample ordinary edges respecting both independence requirements.
    def possible(x, y):
        return x[0] != y[0] and all(x[2][f] != y[2][f]
                                     for f in x[2].keys() & y[2].keys())
    users = [x for f, paths in selected for x in paths]
    es = {frozenset((x[:2], y[:2])) for x, y in combinations(users, 2)
          if possible(x, y) and rng.randrange(15) == 0}
    retained = []
    for f, paths in selected:
        if not any(frozenset((x[:2], y[:2])) in es
                   for x, y in combinations(retained+paths, 2)):
            retained.extend(paths)
    conflicts = {f for x, y in combinations(retained, 2)
                 for f in x[2].keys() & y[2].keys() if x[2][f] != y[2][f]}
    assert len({x[:2] for x in retained}) == len(retained)
    assert conflicts <= active
    price = len(conflicts)+len({x[0] for x in retained})
    assert 4*price <= 3*len(retained)
    # Free pairs plus a separate exceptional pair per participating tree.
    # Requested bits forbid their endpoint. Take all remaining pairs.
    choice = {i: 1-bits[i] for i in range(len(bits)) if i not in conflicts}
    for i, leaf, x in retained:
        for f, bit in x.items():
            if f in choice:
                assert choice[f] != bit
    assert len(choice)+len(retained)-len({x[0] for x in retained}) >= len(bits)+len(retained)//4
    return len(retained)//4


def qualify():
    # Exact joint formula, including common equal bits and active labels.
    p = Q(1, 5)
    for x, y in [({0: 0, 1: 1}, {1: 0, 2: 1}),
                 ({0: 0, 2: 0}, {2: 0, 1: 1}), ({0: 1}, {1: 1})]:
        shared = x.keys() & y.keys()
        s = sum(x[f] != y[f] for f in shared)
        u = len(shared)-s
        total = internal = 0
        for states in product(range(3), repeat=3):
            if all(states[f] in (2, v) for a in (x, y) for f, v in a.items()):
                k = states.count(2)
                mass = p**k*((1-p)/2)**(3-k)
                total += mass
                if any(states[f] == 2 for f in shared):
                    internal += mass
        assert total == p**s*((1+p)/2)**(len(x)+len(y)-2*s-u)
        if not s:
            assert internal <= 2*p*u*total


if __name__ == "__main__":
    rng = Random(151)
    small = [{1: 0, 2: 1, 3: 2}, {1: 0, 2: 2, 3: 1}, {1: 1, 2: 0, 3: 2}]
    coupling(small, {})
    coupling(small, {0: 1})
    coupling(small, {2: 0, 1: 1})
    matching_test(small*16)  # t*w^2 = 64*L
    qualify()
    count = 0
    for _ in range(120):
        trees = [dict(enumerate(rng.sample(range(9), 7), 1)) for _ in range(24)]
        moment(*trees[:2], set(rng.sample(range(9), 6)), 1)
        repeat = {1: 0, 2: 1, 3: 1, 4: 2, 5: 4, 6: 2, 7: 5}
        moment(repeat, trees[0], set(range(9)), 2)
        bits = [rng.randrange(2) for _ in range(9)]
        active = {i for i in range(9) if rng.randrange(5) == 0}
        count += audit(trees, bits, active, rng)
    assert count > 0
    print("Exact path laws, matching, 240 moments, edge bills and", count,
          "retained quartets passed.")
