"""Small checks for FixedOwners. No Ramsey-value search."""
from itertools import combinations
from random import Random

from protected_payment import edge, host, safe, subsets


def nomination(rng):
    # An envelope of possible nominations with unique block owners
    # on T. A pair of possible targets cannot both see its source's
    # neighbour in X, by four-clique exclusion.
    X = set(range(4))
    T, S = set(range(4, 10)), set(range(10, 16))
    own = {y: rng.choice(sorted(X)) for y in T}
    live = {s: {x for x in X if rng.random() < .4} for s in S}
    seen = {s: live[s] | {x for x in X if rng.random() < .2} for s in S}
    target, kind = {}, {}
    for v in S | T:
        opts = S if v in T else T
        kind[v] = rng.choice(["none", "bare", "flex", "forced"])
        n = dict(none=0, bare=1, flex=2, forced=1)[kind[v]]
        candidates = []
        for q in combinations(sorted(opts), n):
            if kind[v] in ("bare", "flex"):
                if v in T and all(own[v] in seen[s] for s in q):
                    continue
                if v in S and len({own[y] for y in q}) == 1 and own[q[0]] in seen[v]:
                    continue
            candidates.append(q)
        target[v] = rng.choice(candidates) if candidates else ()
    plus = {s: set() for s in S}
    forced = {s: set() for s in S}
    for v in target:
        for u in target[v]:
            y, s = (v, u) if v in T else (u, v)
            plus[s].add(own[y])
            if kind[v] == "forced":
                forced[s].add(own[y])
    bills = {}
    for active in subsets(X):
        b = {y for y in T if own[y] in active}
        l = {s for s in S if active & live[s]}
        paid = set()
        for v in b | l:
            if not target[v] or not set(target[v]) <= (b | l):
                continue
            if v in b:
                s = min(target[v], key=lambda a: own[v] in seen[a])
            else:
                s = v
            paid.add(s)
        for s in paid:
            assert active & live[s] & forced[s] or any(
                x != y for x in active & plus[s] for y in active & live[s])
        bills[active] = len(paid)
    for p in (1, .5, .25, .125):
        mean = sum(p**len(i)*(1-p)**(len(X)-len(i))*bills[i] for i in bills)
        bound = sum(p*len(forced[s] & live[s]) +
                    min(1, p*len(plus[s]))*min(1, p*len(live[s])) for s in S)
        assert mean <= bound+1e-9


def matching(rng):
    # Disjoint T blocks, with S exclusions specific to each owner.
    X = range(4)
    S = set(range(8))
    blocks = [(x, j) for x in X for j in range(4)]
    base = {x: [edge(*rng.sample(sorted(S), 2)) for _ in range(5)] for x in X}
    force = {b: {s for s in S if rng.random() < .2} for b in blocks}
    used = {x: set() for x in X}
    matches = []
    left = []
    for b in blocks:
        x = b[0]
        a = next((a for a in base[x] if not a & used[x] and a & force[b]), None)
        if a:
            matches.append((b, a))
            used[x].update(a)
        else:
            left.append(b)
    assert sum(map(len, used.values())) == 2*len(matches)
    for b in left:
        x = b[0]
        live = set().union(*(a for a in base[x] if not a & used[x]))
        assert not live & force[b]


def path_control():
    # p,s,y,z in the link of x. Two tips a,b force s -> y.
    edges = {edge(*e) for e in ("xp", "xs", "xy", "xz", "ps", "sy", "yz",
                                "sa", "sb", "ya", "yb", "yw", "zw",
                                "ac", "yc", "bd", "yd")}
    bad = host(edges)
    t = set("yzab")
    assert safe(bad, t)
    assert {q-{"s"} for q in bad if "s" in q and q-{"s"} <= t} == {
        edge("a", "y"), edge("b", "y")}
    residual = {e for e in edges if not e & set("xps")}
    assert safe(host(residual), t)
    assert not safe(host({e for e in residual if "w" not in e}), t)
    assert all(edge("x", v) not in edges for v in "abw")


def reservations(rng):
    pool = set(range(18))
    options = {i: [frozenset(rng.sample(sorted(pool), rng.randint(2, 5)))
                   for _ in range(14)] for i in range(7)}
    used = set()
    full = set()
    for i, rows in options.items():
        for _ in range(2):
            row = next((a for a in rows if not a & used), None)
            if row is None:
                break
            used.update(row)
        else:
            full.add(i)
    assert all(i in full or all(a & used for a in rows) for i, rows in options.items())


if __name__ == "__main__":
    rng = Random(151)
    path_control()
    for _ in range(250):
        nomination(rng)
        matching(rng)
        reservations(rng)
    print("Intrinsic path control and 250 nomination, matching and reservation trials passed")
