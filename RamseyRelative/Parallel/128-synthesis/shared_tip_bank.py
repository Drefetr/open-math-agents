"""Finite checks for SharedTipBank.md, standard library only."""
from itertools import combinations, product
from fractions import Fraction as F
from random import Random


def subsets(s):
    s = sorted(s)
    for i in range(len(s)+1):
        for t in combinations(s, i):
            yield frozenset(t)


def edges(s):
    return set(combinations(sorted(s), 2))


def tips(g, v, edge):
    return {x for x in v-set(edge) if edges(set(edge) | {x})-{edge} <= g}


def safe(g, v, s):
    return s <= v and all(w and not w & s for w in
                          (tips(g, v, e) for e in edges(s) & g))


def check_weights():
    # Repeat designations, including tipped pairs with identical lists.
    rng = Random(151)
    v = set(range(40))
    trials = 0
    for _ in range(200):
        live, seen, designations, lists = v.copy(), set(), [], []
        charge = 0
        threshold = 3
        for j in range(5):
            heavy = {x for x in live if designations.count(x) > threshold}
            assert len(heavy)*threshold <= len(designations)
            eligible = live-heavy
            layer = set(rng.sample(sorted(eligible), 4))
            charge += sum(designations.count(x) for x in layer)
            live -= layer
            seen |= layer
            for _ in range(6):
                row = rng.sample(sorted(eligible-layer), 3)
                for _ in range(rng.randint(1, 2)):
                    lists.append(set(row))
                    designations.append(row[0])
        trapped = sum(w <= seen for w in lists)
        assert trapped <= charge <= threshold*len(seen)
        trials += 1
    print(trials, "ordered designation trials")


def check_sample():
    # Exact average of physical charges for all samples with overlap.
    v = set(range(10))
    raw = {0, 1, 2, 3, 4, 5, 6}
    lists = [((0, 1), {3, 4}), ((0, 2), {3, 4}),
             ((3, 4), {5, 7}), ((4, 5), {7, 9}), ((1, 2), {6, 8})]
    p = F(1, 3)
    bank_cost = loss = F(0)
    for sample in subsets(v):
        bank, keep = set(sample), raw-sample
        for (x, y), w in lists:
            if w & bank:
                continue
            if w-raw:
                bank.add(min(w-raw))
            else:
                keep.discard(x)
        assert not bank & keep
        assert all(not set(e) <= keep or w & bank for e, w in lists)
        prob = p**len(sample)*(1-p)**(len(v)-len(sample))
        bank_cost += prob*len(bank)
        loss += prob*len(raw-keep)
    assert loss <= len(raw)*p+2*(1-p)**2
    assert bank_cost <= len(v)*p+3*(1-p)**2
    print("1024 shared samples passed")


def check_reservations():
    # Multiple earliest spines with overlapping pools of future tips.
    rng = Random(128)
    tested = 0
    for _ in range(60):
        layers = [{0, 1, 2}, {3, 4, 5}]
        v = set(range(45))
        g = set(product(layers[0], layers[1]))
        for z in range(6, 45):
            g.update((i, z) for i in range(6) if rng.random() < .55)
        reserved, lots = set(), {}
        for e in sorted(g):
            if e[1] >= 6:
                continue
            available = tips(g, v, e)-reserved-set(range(6))
            lot = set(sorted(available)[:4])
            reserved |= lot
            lots[e] = lot
        later = set(sorted(v-reserved-set(range(6)))[:2])
        used = set()
        for e, lot in lots.items():
            thirds = sorted(tips(g, later, e))
            if not thirds:
                continue
            assert len(lot) == 4
            for j, z in enumerate(thirds):
                part = set(sorted(lot)[j::len(thirds)])
                assert len(part) >= 2 and not part & used
                assert all(tuple(sorted((x, z))) not in g for x in part)
                used |= part
                tested += 1
    assert tested > 0
    print(tested, "disjoint diamond assignments")


def check_choices():
    # Two records and residual points. Same-layer edges between records
    # and the remainder remain supported by additional private tips.
    count = 0
    for kind in range(1, 4):
        for mask in range(16):
            g, layers, menus, bank = set(), {}, [], set()
            for i in range(2):
                x, y, z, w = range(4*i, 4*i+4)
                layers[x], layers[y] = 0, 1
                g.add((x, y))
                if kind == 1:
                    menus.append([{x}, {y}])
                else:
                    g.update(edges({x, y, z}))
                    layers[z] = 0 if kind == 2 else 2
                    if kind == 2:
                        menus.append(list(map(set, combinations([x, y, z], 2))))
                        bank.add(w)
                        g.update({(x, w), (z, w)})
                    else:
                        bank.add(w)
                        g.update({(x, w), (y, w)})
                        menus.append([{x, z, w}, {y, z, w}])
            for i in range(4):
                layers[8+i] = i % 2
            for j, e in enumerate([(0, 8), (4, 8), (1, 9), (5, 11)]):
                if mask & (1 << j):
                    bank.add(12+j)
                    g.update(edges(set(e) | {12+j}))
            g.add((8, 9))
            v = set(layers) | bank
            assert all(safe(g, v, {x for x in layers if layers[x] == i})
                       for i in range(3))
            assert not any(edges(t) <= g for t in combinations(v, 4))
            for s in subsets(range(8, 12)):
                if safe(g, v, s):
                    for a, b in product(*menus):
                        assert safe(g, v, s | a | b)
                        count += 1
    print(count, "mixed extension tests")


if __name__ == "__main__":
    check_weights()
    check_sample()
    check_reservations()
    check_choices()
