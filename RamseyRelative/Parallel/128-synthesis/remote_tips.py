"""Direct checks for RemoteTips. No search over Ramsey orders."""
from itertools import combinations
from math import log2
from random import Random

from contact_tables import add, edge, subs
from heavy_wiring import graph
from return_joins import induced


def check_path(n, tips):
    # Test every selection of sites against all potential surviving pairs.
    assert all(j-i >= 3 for i, j in tips)
    count = 0
    for sites in subs(range(n-1))[1:]:
        U = sites | {i+1 for i in sites}
        charged = {i for i, j in tips if i in U and j in U and i+1 not in sites}
        assert len(U-charged) >= len(sites)+1
        count += 1
    return count


def spacing():
    # Without spacing, the two disjoint activated conflicts really cost two.
    ends = {0, 1, 4, 5}
    bad = [{0, 4}, {1, 5}]
    assert max(len(A) for A in subs(ends) if all(not e <= A for e in bad)) == 2
    total = 0
    for n in range(4, 10):
        for owners in subs(range(n-3)):
            if all(i+1 not in owners for i in owners):
                total += check_path(n, [(i, j) for i in owners for j in range(i+3, n)])
    return total


def schedule(F, B, s):
    D = max(map(len, F.values()))
    live, order = set(F), []

    def choices():
        neutral = {x for x in live if not B[x] & live}
        remaining = live-neutral
        parents = []
        while remaining:
            group = {min(remaining)}
            while True:
                larger = group | (set.union(*(B[x] for x in group)) & live)
                if larger == group:
                    break
                group = larger
            assert len(group) <= s
            leaf = next(x for x in group if len(B[x] & live) == 1)
            parents.append(min(B[leaf] & live))
            remaining -= group
        return neutral, parents

    def available(candidates):
        allowed = set(candidates)
        for i in order[-2:]:
            allowed -= F[i]
        return allowed

    while True:
        neutral, parents = choices()
        if not parents or len(neutral) > 2*D:
            break
        live.remove(parents[0])
    rounds = 0
    while True:
        neutral, parents = choices()
        r = len(live-neutral)
        if r < 4*D:
            break
        rounds += 1
        cutoff = r//(4*D)
        unseen = live-neutral
        before = len(live)
        while unseen:
            root = min(unseen)
            todo = [root]
            parent = {root: None}
            unseen.remove(root)
            for x in todo:
                for y in B[x] & unseen:
                    todo.append(y)
                    parent[y] = x
                    unseen.remove(y)
            size = dict.fromkeys(todo, 1)
            for x in reversed(todo):
                if size[x] > cutoff:
                    live.remove(x)
                elif x != root:
                    size[parent[x]] += size[x]
        assert before-len(live) < 4*D
        while True:
            neutral, parents = choices()
            if len(parents) <= 2*D:
                break
            x = min(available(parents))
            order.append(x)
            live.remove(x)
            y = min(available(choices()[0]))
            order.append(y)
            live.remove(y)
        assert 2*len(live-neutral) <= r
    assert rounds <= log2(1+len(F)/D)
    while available(neutral):
        y = min(available(neutral))
        neutral.remove(y)
        order.append(y)
    assert len(F)-len(order) <= 8*D+1+4*D*rounds
    assert all(not set(order[i+1:i+3]) & F[x] for i, x in enumerate(order))
    pay = {i for i, x in enumerate(order) if set(order[i+1:]) & B[x]}
    assert all(i+1 not in pay for i in pay)
    return len(order), len(pay), rounds


def schedules():
    rng = Random(151)
    out = []
    for _ in range(30):
        n = 120
        s = rng.choice([2, 3, 5, 12, 30, n])
        edges = [(i, rng.randrange(i-i % s, i)) for i in range(n) if i % s]
        B = graph(n, edges)
        F = graph(n, edges)
        for i in range(n):
            j = rng.randrange(n)
            if i != j and rng.random() < .2:
                edge(F, i, j)
        out.append(schedule(F, B, s))
    assert sum(p for _, p, _ in out) > 100 and max(o[2] for o in out) >= 2
    return tuple(map(sum, zip(*out)))


def triangles(g):
    return {frozenset((x, y, z)) for x in g for y in g[x] for z in g[x] & g[y]}


def physical(m):
    g = graph(1, [])
    a, b, pins = [], [], []
    for _ in range(m):
        i, j, v = add(g), add(g), add(g)
        a.append(i)
        b.append(j)
        pins.append(v)
        edge(g, i, j)
        for x in (i, j):
            rim = [v]+[add(g) for _ in range(4)]
            for u, w in zip(rim, rim[1:]+rim[:1]):
                edge(g, x, u)
                edge(g, u, w)
                z = add(g)
                edge(g, z, u)
                edge(g, z, w)
    fillers = [add(g), add(g)]+b
    path = [x for i in range(m) for x in (a[i], fillers[i])]+fillers[m:]
    for x in path:
        edge(g, 0, x)
        edge(g, x, add(g))
    W = set(g)-{0}-set(path)
    out = induced(g, W)
    tips = [(path.index(i), path.index(j)) for i, j in zip(a, b)]
    for k, (i, j) in enumerate(zip(path, path[1:])):
        row = (g[i] | g[j]) & W
        if k and path[k-1] in a:
            v = pins[a.index(path[k-1])]
            assert not g[v] & row
            row.add(v)
        x = len(g)+k
        out[x] = set()
        for u in row:
            edge(out, x, u)
        for y in (i, j):
            assert all(g[u] & g[y] or not out[u] & out[x] for u in g[y] & W)
    for f in (g, out):
        assert all(not set.intersection(*(f[u] for u in T)) for T in triangles(f))
    assert len(g)-len(out) == 2
    assert all(bool(g[u] & g[v]) == bool(out[u] & out[v])
               for u, v in combinations(W, 2) if u in g[v])
    assert all(not out[len(g)+i+1] & out[v] and v in out[len(g)+i+1]
               for (i, j), v in zip(tips, pins))
    return len(g), len(out), check_path(len(path), tips)


if __name__ == "__main__":
    print("spaced selections", spacing())
    print("ordered labels, paying positions, rounds", schedules())
    print("physical orders and selections", [physical(m) for m in (3, 4, 5)])
