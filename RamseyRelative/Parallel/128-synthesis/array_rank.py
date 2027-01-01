"""Checks of the two-boundary formula. No enumeration of hosts."""
from itertools import combinations, product
from protected_payment import edge, host, subsets, safe
from spine_refunds import attach, graph
from array_returns import neighbours


def matching(left, right, edges):
    mates = {}

    def extend(a, visited):
        for b in right:
            if b in visited or edge(a, b) not in edges:
                continue
            visited.add(b)
            if b not in mates or extend(mates[b], visited):
                mates[b] = a
                return True
        return False

    return sum(extend(a, set()) for a in left)


def instance(p, split=False):
    ids = range(p)
    x, y, site = [[f"{c}{i}" for i in ids] for c in "xys"]
    g = set()
    for i, j in combinations(ids, 2):
        g |= graph((x[i], y[j], f"w{i}{j}"))
        if split:
            u = f"u{i}{j}"
            g.update(edge(u, a) for a in [x[j], y[i], f"v{i}{j}"])
    if split:
        for i in ids:
            g.add(edge(f"t{i}", y[i] if 2*i < p else x[i]))
    rows = {site[i]: neighbours(g, x[i]) | neighbours(g, y[i]) for i in ids}
    out = attach(g | {edge(x[i], y[i]) for i in ids}, rows)
    return x, y, site, host(g), host(out), set().union(*g)-set(x+y)


def boundary(x, y, sites, conflicts, r):
    p = len(x)
    best = 0
    available = {v for v in set(x+y) | sites if safe(conflicts, r | {v})}
    pairs = {edge(u, v) for u, v in combinations(available, 2)
             if not safe(conflicts, r | {u, v})}
    for a, b in product(range(p+1), range(-1, p)):
        left, right = set(x[a:]), set(y[:b+1])
        for s in sites:
            h = int(s[1:])
            if h <= a:
                left.add(s)
            elif h >= b:
                right.add(s)
        left &= available
        right &= available
        assert not any(f <= left or f <= right for f in pairs)
        best = max(best, len(left | right)-matching(left, right, pairs))
    return len(r)+best


def small():
    x, y, sites, old, new, exterior = instance(3)
    cap = max(len(s) for s in subsets(set(x+y) | exterior) if safe(old, s))
    excesses = 0
    for r in subsets(exterior):
        activated = {(i, j) for i, j in combinations(range(3), 2) if f"w{i}{j}" in r}
        demand = max(0, len(r)+6-cap)
        choices = [m for m in subsets(activated) if len(m) == demand
                   and len({i for i, j in m}) == len({j for i, j in m}) == demand]
        assert choices
        for installed in subsets(sites):
            best = len(r)
            for v in subsets(set(x+y) | installed):
                if not safe(new, r | v):
                    continue
                size = len(r)+len(v)
                best = max(best, size)
                if size <= cap:
                    continue
                excesses += 1
                active = {i for i, s in enumerate(sites) if s in v}
                empty = sum(x[i] not in v and y[i] not in v for i in active)
                for m in choices:
                    assert sum(i in active and j in active for i, j in m) >= empty+size-cap
                    arcs = {i: j for i, j in m if i in active and j in active}
                    blocked = False
                    for i in arcs:
                        j = arcs[i]
                        while True:
                            if y[i] in v and x[j] in v:
                                blocked = True
                            if j not in arcs:
                                break
                            j = arcs[j]
                    assert blocked
            assert boundary(x, y, installed, new, r) == best
    assert excesses


def split_control():
    x, y, sites, old, new, exterior = instance(6, True)
    r = {v for v in exterior if v[0] in "wv"}
    cap = len(r)+9
    assert safe(old, r | {f"t{i}" for i in range(6)} | set(x[:3]))
    assert len(r)+len(x+y)-cap == 3
    assert all(safe(new, r | {s}) for s in sites)
    # Sample different releases and a missing forward tip, without a
    # powerset search on the large exterior.
    for t in [set(), {"t0"}, {"t2", "t4"}, {f"t{i}" for i in range(6)}]:
        for lost in [set(), {"w03"}, {"w12", "w34"}]:
            assert boundary(x, y, set(sites), new, (r | t)-lost) <= cap


if __name__ == "__main__":
    small()
    split_control()
    print("Array rank: all small traces/installations, matching paths and split controls passed")
