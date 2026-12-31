"""Algebraic controls for ColumnLoads. No enumeration of host graphs."""
from collections import Counter
from itertools import product
from math import ceil


def loads(sets, weights):
    return sum((Counter({v: w for v in a}) for w, a in zip(weights, sets)), Counter())


def choose(options, weights, b):
    def value(a):
        return sum(max(0, x - 4*b) for x in loads(a, weights).values())
    selected = [o[0] for o in options]
    switches = 0
    while True:
        before = value(selected)
        for j, menu in enumerate(options):
            selected[j] = min(menu, key=lambda a: value(selected[:j]+[a]+selected[j+1:]))
        if value(selected) == before:
            break
        switches += 1
    count = loads(selected, weights)
    hot = {v for v in count if count[v] >= 5*b}
    z = {v for v in count if count[v] >= 3*b}
    for a, menu in zip(selected, options):
        assert all(len(other & z) >= len(a & hot) for other in menu)
    cost = sum(count[v] for v in hot)
    assert cost <= 5*value(selected)
    assert 4*b*cost <= sum(weights[i]*weights[j]*len(a & c)
                           for i, a in enumerate(selected)
                           for j, c in enumerate(selected) if i != j)
    return switches, cost


def prefixes(weights, b):
    length = ceil(sum(weights)/b)
    used = [0]*length
    for w in weights:
        # Force the least convenient half to be the only acceptable choices.
        acceptable = sorted(range(length), key=used.__getitem__, reverse=True)[:ceil(length/2)]
        i = min(acceptable, key=used.__getitem__)
        assert used[i] <= 3*b
        used[i] += w
    assert max(used) <= 4*b


def joint():
    # A single physical point may have all three roles in different units.
    b = 2
    r = 1024*b
    universe = set(range(5*r//32))
    first = set(range(r//8, r//8+r//32))
    second = universe-first
    assignments = [(first, second)]*b + [(set(), universe)]*(5*b+4*b)
    count = Counter(v for p, t in assignments for v in p | t)
    assert max(count.values()) == 10*b
    assert sum(count.values()) >= (5*r//32)*len(assignments)
    assert len(count) >= 16*len(assignments)


if __name__ == '__main__':
    pinned = set(range(4))
    options = [[pinned, pinned | {10+i}] for i in range(6)]
    options += [[pinned, {8,9}]]
    assert choose(options, [2]*7, 2)[0] > 0
    assert choose(options, [2]*7, 2)[1] > 0
    assert choose([[{1}, {i+10}] for i in range(8)], [1]*8, 1)[1] == 0
    for weights in product(range(1, 4), repeat=6):
        prefixes(weights, 3)
        choose(options, list(weights)+[3], 3)
    joint()
    print("Checked 729 weighted option and prefix inputs, forced overlap, escape, joint charge")
