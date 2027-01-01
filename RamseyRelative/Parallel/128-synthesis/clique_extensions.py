"""Small diagnostics for CliqueExtensions. No cap or Ramsey-table search."""
from itertools import combinations
from random import Random
from selective_targets import sides


def faces(labels, pairs, q):
    return {frozenset(t) for j in range(2, q+1)
            for t in combinations(labels, j) if sides(t) <= pairs}


def pair(e, group):
    return frozenset(group[v] for v in e)


def peel(group, edges, T, q, rng):
    V, E = set(group), set(edges)
    labels = set(group.values())
    pairs = {pair(e, group) for e in E}
    assert all(len(p) == 2 for p in pairs)
    F = faces(labels, pairs, q)
    start = F.copy()
    h = max([1]+[sum(i in p for p in pairs) for i in labels])
    exceptional = set()
    losses = []
    while True:
        adj = {x: set() for x in V}
        for x, y in E:
            adj[x].add(group[y])
            adj[y].add(group[x])
        ext = {f: set() for f in F if len(f) < q}
        for f in F:
            if len(f) >= 3:
                for i in f:
                    ext[f-{i}].add(i)
        moves = [(0, x) for x in V if len(adj[x]) < T]
        moves += [(1, f) for f in ext if len(ext[f]) < T]
        if not moves:
            break
        mode, item = rng.choice(moves)
        if mode == 0:
            V.remove(item)
            exceptional |= {pair(e, group) for e in E if item in e}
            E = {e for e in E if item not in e}
            active = {pair(e, group) for e in E}
            F = {f for f in F if sides(f) <= active}
        else:
            lost = {f for f in F if item <= f}
            losses.append((item, ext[item], lost))
            F -= lost
            if len(item) == 2:
                E = {e for e in E if pair(e, group) != item}
    W = set(group)-V
    remnants = {pair(e, group) for e in edges if e <= W}-exceptional
    surviving = {f for f in start if len(f) == q and sides(f) <= remnants}
    assert len(exceptional) <= len(W)*(T-1)
    total = 0
    for f, options, lost in losses:
        charged = lost & surviving
        assert all(g-f <= options for g in charged)
        assert len(charged) <= (T-1)*h**(q-len(f)-1)
        total += len(charged)
    assert total == len(surviving) <= q*len(group)*T*h**(q-2)
    return (V, E, F), total


def role_bound(group, E, q):
    labels = set(group.values())
    witnesses = {pair(e, group): e for e in E}
    limit = [1]
    for i in range(1, len(group)+1):
        limit.append(1+i*limit[-1])
    for f in faces(labels, set(witnesses), q):
        used = set().union(*(witnesses[p] for p in sides(f)))
        u = max(sum(group[v] == i for v in used) for i in f)
        assert len(f) <= limit[u]
        for i in f:
            for v in used:
                if group[v] != i:
                    continue
                common = {j for j in f-{i} if v in witnesses[frozenset((i, j))]}
                blocked = {w for j in common for w in witnesses[frozenset((i, j))]}
                assert all(not witnesses[p] & blocked for p in sides(common))


def binary(j):
    group = {(i, bit): i for i in range(2**j) for bit in range(j)}
    E = set()
    for x, y in combinations(range(2**j), 2):
        bit = j-(x ^ y).bit_length()
        E.add(frozenset(((x, bit), (y, bit))))
    return group, E


def checks(rng):
    total = positive = stable = 0
    group, E = binary(3)
    role_bound(group, E, 5)
    for q in (4, 5):
        for T in (1, 2, 3, 4):
            for i in range(10):
                S = E if i == 0 else {e for e in E if rng.random() < .86}
                first, count = peel(group, S, T, q, rng)
                assert first == peel(group, S, T, q, rng)[0]
                larger = peel(group, E, T, q, rng)[0]
                assert all(x <= y for x, y in zip(first, larger))
                if q == 4 and T == 2 and i == 0:
                    assert first[0] == {x for x in group if x[1] < 2}
                total += 1
                positive += count > 0
                stable += bool(first[0])
    assert positive and stable
    print("Runs, positive first-loss counts, nonempty stable systems:", total, positive, stable)


if __name__ == "__main__":
    checks(Random(151))
