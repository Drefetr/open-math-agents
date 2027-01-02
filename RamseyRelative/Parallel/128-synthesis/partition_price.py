"""Local checks of PartitionPrice. Exact sets, floating-point potential."""
from itertools import combinations, product
from math import e, log, sqrt

from shared_diamond_payments import forbidden, safe, sets, top
from support_price import supports


def partitions(v):
    if not v:
        yield ()
        return
    x = min(v)
    for rest in partitions(v-{x}):
        yield ({x},) + rest
        for i, block in enumerate(rest):
            yield rest[:i] + (block | {x},) + rest[i+1:]


def errors(parts, edges, original):
    host = set().union(*parts)
    side = {x: i for i, p in enumerate(parts) for x in p}
    out = set()
    for pair, tips in supports(host, edges).items():
        a, b = pair
        if side[a] != side[b]:
            if pair in original:
                out.add(pair)
            for z in tips:
                if side[z] not in {side[a], side[b]}:
                    out.add(pair | {z})
        else:
            for x in tips:
                for y in tips:
                    if side[x] == side[a] != side[y]:
                        out.add(pair | {x, y})
    return out


def compatible(parts, edges, original):
    choices = []
    for part in parts:
        local = forbidden(part, edges)
        choices.append([t for t in sets(part) if safe(t, local)])
    return all(safe(set().union(*row), original) for row in product(*choices))


def steps(part, host, edges, original):
    graph = set()
    for pair, tips in supports(host, edges).items():
        if not pair <= part:
            continue
        if pair in original or tips-part:
            graph.add(pair)
        graph.update(frozenset(p) for p in combinations(tips & part, 2))
    return graph


def credit(a):
    return sqrt(a*log(e**2+a))


def price_test():
    # A diamond, a triangle and a bare edge, in one connected graph.
    v = set(range(6))
    edges = set(map(frozenset, [(0, 1), (0, 2), (1, 2), (0, 3),
                                (1, 3), (2, 4), (2, 5), (4, 5), (3, 5)]))
    original = forbidden(v, edges)
    lam, mu, tau = 0.52, 0.20, 0.49
    states = []
    for host in sets(v):
        rank = len(next(iter(top(host, forbidden(host, edges)))))
        count = sum(len(tips) >= 2 for tips in supports(host, edges).values())
        for parts in partitions(host):
            bad = errors(parts, edges, original)
            assert (not bad) == compatible(parts, edges, original)
            if bad:
                continue
            score = len(host)-lam*rank-mu*count+tau*sum(credit(len(p)) for p in parts)
            states.append((score, host, parts, rank, count))
    _, start, old, c, m = max(states, key=lambda item: item[0])
    assert len(old) >= 2 and any(len(p) >= 2 for p in old)
    checked = 0
    for _, host, parts, rank, count in states:
        if not host <= start or not all(any(t <= p for p in old) for t in parts):
            continue
        w = start-host
        cost = sum(len(p & w)*(1+tau*credit(len(p))/len(p)) for p in old)
        bonus = 0
        for p in old:
            sizes = sorted(len(t) for t in parts if t <= p)
            bonus += sum(map(credit, sizes[:-1]))
        assert cost+1e-10 >= lam*(c-rank)+mu*(m-count)+tau*bonus/4
        checked += 1

    # At every admissible state, split along any union of step components.
    for _, host, parts, _, _ in states:
        for p in parts:
            graph = steps(p, host, edges, original)
            for a in sets(p):
                if not a or a == p or any(len(q & a) == 1 for q in graph):
                    continue
                split = tuple(t for t in parts if t != p)+(a, p-a)
                assert not errors(split, edges, original)
    return len(states), checked


def triangle_test():
    v = {0, 1, 2}
    edges = {frozenset(p) for p in combinations(v, 2)}
    original = forbidden(v, edges)
    singletons = tuple({x} for x in v)
    assert not compatible(singletons, edges, original)
    assert all(compatible(row, edges, original) for row in combinations(singletons, 2))
    assert all(compatible(row, edges, original) for row in partitions(v) if len(row) == 2)
    assert steps({0, 1}, v, edges, original) == {frozenset({0, 1})}
    assert not steps({0, 1}, {0, 1}, edges, original)
    assert 2*credit(1) > credit(2)


def split_gain():
    # A pentagon and private two-edge paths. Only the local gain is tested.
    core = set(range(5))
    edges = {frozenset((x, (x+1) % 5)) for x in core}
    leaves = {6, 8, 10}
    middle = {x-1 for x in leaves}
    for x in leaves:
        edges.update([frozenset((0, x-1)), frozenset((x-1, x))])
    v = core | middle | leaves
    fs = forbidden(v, edges)
    assert len(next(iter(top(v, fs)))) == len(next(iter(top(v-middle, fs))))
    assert not any(supports(v, edges).values())
    assert compatible((core,)+tuple({x} for x in leaves), edges, fs)
    assert 2*(credit(len(core))+len(leaves)*credit(1)-credit(len(v))) > len(middle)


if __name__ == "__main__":
    split_gain()
    triangle_test()
    print("PartitionPrice passed. Admissible states and priced refinements:", price_test())
