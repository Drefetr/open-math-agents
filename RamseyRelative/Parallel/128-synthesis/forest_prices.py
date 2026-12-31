"""Deterministic small checks for ForestPrices.md. Run with assertions enabled."""
from itertools import combinations
from random import Random
from cut_rewiring import safe, edge, powers
from marked_depth import marks, nb


def forest(v, e):
    left = set(v)
    while left:
        x = next((i for i in left if len(nb(e, i) & left) <= 1), None)
        if x is None:
            return False
        left.remove(x)
    return True


def interactions(m, labels):
    return {edge(i, j) for i, j in combinations(range(len(labels)), 2)
            if edge(labels[i], labels[j]) in m}


def construction(v, e, labels):
    m = marks(v, e)
    j = interactions(m, labels)
    support = set(labels)
    left = set(range(len(labels)))
    p = c = 0
    order = []
    while left:
        root = next((i for i in left if nb(m, labels[i])-support), min(left))
        outside = nb(m, labels[root])-support
        c += 1
        p += bool(outside)
        left.remove(root)
        queue = [(root, min(outside) if outside else None)]
        for i, target in queue:
            order.append((i, target))
            for child in sorted(nb(j, i) & left):
                left.remove(child)
                queue.append((child, len(v)+i))
    w = {x: 1+labels.count(x) for x in v}
    a, f = set(v), set(e)

    def rank():
        return max(sum(w[x] for x in u) for u in safe(a, f))

    cap = rank()
    for i, target in order:
        x, z = labels[i], len(v)+i
        row = nb(f, x)
        if target is not None:
            assert w[target] == 1
            row.remove(target)
        w[x] -= 1
        w[z] = 1
        a.add(z)
        f.update(edge(z, y) for y in row)
        assert rank() <= cap
    beta = len(j)-len(labels)+c
    cost = len(marks(a, f))-len(m)
    assert cost <= sum(len(nb(m, x)) for x in labels)+beta-p
    assert (beta == 0) == forest(range(len(labels)), j)
    if not beta and m:
        assert cost < len(labels)*max(len(nb(m, x)) for x in v)
    return beta > 0, p > 0


def prefixes(v, e):
    cap = max(map(len, safe(v, e)))
    chain = []
    for _ in range(3):
        m = marks(v, e)
        x = max(v, key=lambda i: len(nb(m, i)))
        v = v-{x}
        e = {a for a in e if x not in a}
        chain.append((v, e))
    labels = []
    history = []
    checks = 0
    for a, f in chain:
        choices, m = safe(a, f), marks(a, f)
        for x in sorted(v):
            while True:
                trial = labels+[x]
                if not forest(range(len(trial)), interactions(m, trial)):
                    break
                if any(len(u)+sum(t in u for t in trial) > cap for u in choices):
                    break
                labels = trial
        tight = [u for u in choices if len(u)+sum(t in u for t in labels) == cap]
        missing = v-set().union(*tight)
        assert 2*len(missing) <= sum(len(nb(m, t)) for t in labels)
        for x in missing:
            assert not forest(range(len(labels)+1), interactions(m, labels+[x]))
        for old, old_m, size in history:
            for u in old:
                lost = {b for b in old_m-m if b <= (u & a)}
                tau = min(len(t)+sum(x in t for x in labels)
                          for t in powers(u & a) if all(b & t for b in lost))
                assert sum(x in u for x in labels[size:]) <= len(u-a)+tau
                checks += 1
        history.append((tight, m, len(labels)))
    return checks


if __name__ == '__main__':
    rng = Random(151)
    cyclic = roots = traces = 0
    for _ in range(80):
        vertices = set(range(7))
        edges = set()
        for i, j in combinations(vertices, 2):
            common = nb(edges, i) & nb(edges, j)
            if rng.random() < .59 and not any(b <= common for b in edges):
                edges.add(edge(i, j))
        cyc, root = construction(vertices, edges, rng.choices(range(7), k=4))
        cyclic += cyc
        roots += root
        traces += prefixes(vertices, edges)
    assert 0 < cyclic < 80 and roots and traces
    print('80 lists, cyclic, with outside roots, trace comparisons:', cyclic, roots, traces)
