"""Finite checks of the deterministic steps of JointSupports, no Ramsey inputs."""
from itertools import combinations, chain
from random import Random


def subsets(s):
    return (set(t) for j in range(len(s)+1) for t in combinations(s, j))


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return {(u, v): adj[u] & adj[v] for u in range(n) for v in adj[u] if u < v}


def closure(lists, sampled, start):
    targets = [s for s in lists if s & start and s <= start | sampled]
    current = set(start)
    while True:
        step = next((s-current for s in lists if s & current
                     and len(s-current) >= 2 and s-current <= sampled), None)
        if not step:
            break
        current.update(step)
    assert all(len(s-current) <= 1 for s in targets)
    counts = [sum(bool(s & current) and len(s-current) == r for s in lists)
              for r in (0, 1)]
    assert len(targets) <= sum(counts)
    sole = set().union(*(s-current for s in lists if s & current and len(s-current) == 1))
    assert set().union(*targets)-start <= (current-start) | (sole & sampled)
    return current


def check():
    rng = Random(151)
    tests = 0
    # Tripartite hosts. Two points per sampling block, partial physical vetoes.
    for _ in range(32):
        tips = graph(12, [(i, j) for i, j in combinations(range(12), 2)
                          if i % 3 != j % 3 and rng.random() < .65])
        lists = {e: {x//2 for x in s} for e, s in tips.items()}
        for opened in subsets(range(3)):
            W = {v for v in range(12) if v//2 in opened}
            for z in subsets([6, 8]):
                for d in subsets([7, 9, 10]):
                    start = {v//2 for v in z | d}
                    closure(list(lists.values()), opened, start)
                    for e, s in tips.items():
                        if set(e) & (z | W | d):
                            continue
                        if s-(W | z) and not s-(W | z | d):
                            assert lists[e] & start and lists[e] <= start | opened
                    tests += 1
    assert closure([{0, 1, 2}, {1, 3, 4}, {2, 5}], set(range(1, 6)), {0}) == set(range(5))
    print("Physical veto and block closure cases:", tests)


def groups(a, rounds):
    # Each pivot is blocked by one pair. Extra edges form a bipartite path
    # between successive pairs. All such edges rely on one shared tip.
    m = 4*a*rounds
    hub = 4*m
    edges = []
    for i in range(m):
        u, v, x, z = 4*i, 4*i+1, 4*i+2, 4*i+3
        edges.extend([(u, v), (x, u), (x, v), (z, u), (z, v)])
        if i:
            edges.extend([(u-3, u), (hub, u-3), (hub, u)])
    tips = graph(hub+1, edges)
    W = set(range(2, hub, 4))
    T = set(range(hub))-W-set(range(3, hub, 4))
    H = set(range(hub+1))-W
    assert all((s & H) and not (s & T) for e, s in tips.items() if set(e) <= T)
    used, available = set(), set(range(m))
    for _ in range(rounds):
        lost = [e for e, s in tips.items() if set(e) <= T and not (s & (H-used))]
        conflict = {i: set() for i in available}
        for u, v in lost:
            i, j = u//4, v//4
            if {i, j} <= available:
                assert i != j
                conflict[i].add(j)
                conflict[j].add(i)
        keep = []
        for i in sorted(available):
            if not conflict[i].intersection(keep):
                keep.append(i)
        assert len(keep) >= a
        chosen = set(keep[:a])
        X = set(chain.from_iterable((4*i, 4*i+1) for i in chosen))
        support = X.copy()
        for e, s in tips.items():
            if set(e) <= X:
                support.add(min(s & (H-used)))
        assert not support & used and len(support) <= 2*a+a*a
        assert all(4*i+2 in tips[4*i, 4*i+1] for i in chosen)
        assert all(s & support for e, s in tips.items() if set(e) <= X)
        available -= chosen
        used.update(support)
    assert hub in used


def control(m):
    z = 4*m
    edges = []
    for x in range(0, z, 4):
        u, v, y = x+1, x+2, x+3
        edges.extend([(x, u), (u, v), (v, y), (x, y), (z, u), (z, v)])
    tips = graph(z+1, edges)
    T = {i for i in range(z) if i % 4 in (1, 2)}
    for x in range(0, z, 4):
        assert not tips[x, x+3]
        for pivot, witness in [(x, x+1), (x+3, x+2)]:
            assert [v for v in T if tuple(sorted((v, pivot))) in tips] == [witness]
            assert not tips[tuple(sorted((pivot, witness)))]
        assert tips[x+1, x+2] == {z}
    assert all(i % 4 != 1 or j % 4 != 1 for i, j in tips)


if __name__ == "__main__":
    check()
    for a in (2, 5, 12):
        groups(a, 6)
        control(5*a)
    print("Direct and incidental support packing and common-tip controls passed.")
