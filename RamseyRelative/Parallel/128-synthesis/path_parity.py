"""Check PathParity.md using exact elimination of private path interiors."""
from itertools import combinations, product
from fractions import Fraction
from cut_rewiring import edge, powers


def check():
    bits = range(2)
    ij = list(product(bits, repeat=2))
    labels = set("ABLR")
    n = {x: {f"a{i}{j}" for j in bits} for i, x in enumerate("AB")}
    n.update({x: {f"a{i}{j}" for i in bits} | {f"c{j}"} for j, x in enumerate("LR")})
    n.update({y: {"c0", "c1"} for y in "YZ"})
    pats = {}
    for i, j in ij:
        f, h = f"F{i}{j}", f"H{i}{j}"
        n[f] = {f"a{1-i}{j}"}
        n[h] = {f"c{1-j}"}
        pats[i, j] = frozenset(["AB"[i], "LR"[j], "YZ"[i^j], f, h])
    six = set.union(*n.values())
    direct = {edge("A", "B"), edge("L", "R")}
    edges = direct | {edge(x, y) for x in n for y in n[x]}
    forbidden = {z for z in map(frozenset, combinations(n, 2))
                 if z not in direct and not any(z <= p for p in pats.values())}
    base = set(six)
    interiors = []
    for z in forbidden:
        x = min(z-labels)
        y, = z-{x}
        for _ in bits:
            u, v = f"u{len(interiors)}", f"v{len(interiors)}"
            interiors.append((x, u, v, y))
            edges.update([edge(x, u), edge(u, v), edge(v, y)])
            base.add(u)
    vertices = set().union(*edges)
    adj = {x: set() for x in vertices}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    assert all(not (adj[x] & adj[y]) for x, y in edges)
    assert not any(z <= base for z in edges)
    assert all(adj[x] & base == n[x] for x in labels)
    # Optimize a private path at each of its four endpoint states.
    for left, right in product(bits, repeat=2):
        assert max(a+b for a, b in ij if not (a*b or a*left or b*right)) == 1-left*right
    active = set()
    for s in powers(n):
        if any(z <= s for z in direct):
            continue
        score = len(s)-len(set().union(*(n[x] for x in s)))-2*sum(z <= s for z in forbidden)
        assert score <= 0
        if score+len(s & set("AB")) > 0:
            assert score == 0
            active.add(s)
    assert active == set(pats.values())
    allocations = [(l, r) for l, r in product(n["L"], n["R"])
                   if len(n["A"] | n["B"] | {l, r}) == 6]
    assert allocations == [("c0", "c1")]
    paths = []
    new = []
    for (i, j), s in pats.items():
        src, relay, end = "AB"[i], "LR"[j], "YZ"[i^j]
        # Path interiors have no edge into the six base points.
        steps = [(t, x) for t in n[src] for x in (adj[t] & s)-{src}]
        assert steps == [(f"a{i}{j}", relay)]
        assert (adj[f"c{j}"] & s)-{relay} == {end}
        paths.append({src, f"a{i}{j}", relay, f"c{j}", end})
        t = f"a{1-i}{j}"
        assert t in n[relay]-n[src] and (adj[t] & s)-{relay} == {f"F{i}{j}"}
        new.append({src, f"a{i}{j}", relay, t, f"F{i}{j}"})
    # Last steps only. Each relay has one extra slot and no original supply.
    last = [p & {"L", "R", "c0", "c1", "Y", "Z"} for p in paths]
    assert all(len(z) == 3 and len(z & set("LR")) == 1 for z in last)
    assert last[0].isdisjoint(last[1])
    assert all(z.isdisjoint(set("AB")) for z in last)
    resources = set.union(*paths)
    assert all(a & b for a, b in combinations(paths, 2))
    assert not set.intersection(*paths) and all(set("AB") & p for p in paths)
    assert all(sum(Fraction(1, 2) for p in paths if x in p) <= 1 for x in resources)
    assert not new[0] & new[3]
    assert {"A", "a00", "L"} <= paths[0] and {"L", "c0", "Y"} <= paths[0]
    assert {"B", "a11", "R"} <= paths[3] and {"R", "c1", "Z"} <= paths[1]
    for a, b, c in combinations(paths, 3):
        rows = [next(iter(x & y)) for x, y in [(a, b), (b, c), (a, c)]]
        mat = [[int(x in p) for p in [a, b, c]] for x in rows]
        assert mat == [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    print("Parity control passed:", len(vertices), "vertices, rank", len(base),
          "fixed packing 1, fractional and adaptive 2")


if __name__ == "__main__":
    check()
