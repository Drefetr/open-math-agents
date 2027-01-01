"""Direct controls for ExteriorRows. Standard library only."""
from itertools import combinations, product
from random import Random
from contact_tables import add, edge, subs, triangle_free, rank


def conflicts(g):
    assert all(x not in g[x] for x in g)
    assert all(not all(y in g[x] for x, y in combinations(a, 2))
               for a in combinations(g, 4))
    f = set()
    for x in g:
        for y in g[x]:
            tips = g[x] & g[y]
            if tips:
                f.update(frozenset((x, y, z)) for z in tips)
            else:
                f.add(frozenset((x, y)))
    return f


def trial(rng, full):
    g = {x: set() for x in range(8)}
    X = set(range(2))
    for x, y in combinations(g, 2):
        if {x, y} <= X or rng.random() > .37:
            continue
        common = g[x] & g[y]
        if all(not g[z] & common for z in common):
            edge(g, x, y)
    f = conflicts(g)
    safe = [s for s in subs(g) if not any(a <= s for a in f)]
    D = rng.choice([s for s in safe if not X & s and s])
    clear = {s for s in safe if all(g[v] & D and not g[v] & D & s
                                    for v in D & s)}
    tests = {x: [frozenset([x])] + [a-{x} for a in f if x in a] for x in X}
    packets = []
    for x in X:
        if full or rng.randrange(2):
            packets.append((x, {x}))
        if full:
            packets.extend((x, a) for a in tests[x][1:])
        elif rng.randrange(2):
            packets.append((x, rng.choice(subs(g[x]))))
    def omit(e):
        return D & (e | set().union(*(g[v] for v in e)))
    r = len(packets)
    p = max(1, r+max((len(omit(e)) for x, e in packets), default=0))
    c = max(max(map(len, safe)), p+max(map(len, clear)))
    out = {x: set(g[x]) for x in g}
    for row in [(D-omit(e)) | e for x, e in packets]+[D]*(p+len(X)-r):
        site = add(out)
        for z in row:
            edge(out, site, z)
    bans = conflicts(out)
    sites = set(out)-set(g)
    assert f == {a for a in bans if not a & sites}
    assert all(len(a & sites) <= 1 for a in bans)
    count = 0
    for s in safe:
        disabled = {v for a in bans if a-sites <= s for v in a & sites}
        if len(s)+len(sites)-len(disabled) <= c:
            continue
        count += 1
        assert not full and s in clear
        a = c-p-len(s)
        present = {x: [u for u in tests[x] if u <= s] for x in X}
        discarded = {x for x, e in packets if any(u <= e for u in present[x])}
        assert len(discarded) <= len(disabled)
        # Worst projection on each owner subset is a minimum hitting set.
        for b in subs(X-discarded):
            rows = [u for x in b for u in present[x]]
            assert all(len(z) >= len(b)-a or any(not u & z for u in rows)
                       for z in subs(s))
    return count, int(any(len(u) == 2 for x in X for u in tests[x])), int(
        any(g[v] & D for v in D))


def switches(q):
    g = {i: {q} for i in range(q)}
    g[q] = set(range(q))
    def tree(points):
        if len(points) == 1:
            return
        x, y = add(g), add(g)
        edge(g, x, y)
        for u, part in [(x, points[::2]), (y, points[1::2])]:
            for z in part:
                edge(g, z, u)
            tree(part)
    tree(list(range(q)))
    assert triangle_free(g)
    for use in subs(range(q)):
        assert rank(g, (set(g)-set(range(q))) | use, use) == q


def deleted_tip():
    g = {i: set() for i in range(10)}
    for x, y in [(0, 2), (2, 3), (3, 1), (0, 9), (0, 5), (1, 6), (7, 8), (4, 7)]:
        edge(g, x, y)
    for i in range(4):
        edge(g, i, 4)
    f = conflicts(g)
    good = [s for s in subs(g) if not any(a <= s for a in f)]
    c = max(map(len, good))
    p = c-max(len(s) for s in good if {0, 1} <= s and 4 not in s)+1
    assert p >= 2
    out = {i: g[i]-{4} for i in g if i != 4}
    edge(out, 0, 1)
    lost = frozenset((2, 3))
    assert lost in conflicts(out) and lost not in f
    D = {2, 3, 5, 6, 9}
    for e in [{7}, {8}]+[set()]*(p-1):
        z = max(out)+1
        out[z] = set()
        for y in D | e:
            edge(out, z, y)
    bans = conflicts(out)
    assert lost not in bans
    assert max(len(s) for s in subs(out) if not any(a <= s for a in bans)) <= c
    print("deleted-tip opening passed", c, p)



def main():
    deleted_tip()
    rng = Random(151)
    for full in [True, False]:
        results = [trial(rng, full) for _ in range(180)]
        excess, pairs, marked = map(sum, zip(*results))
        assert pairs and marked and (full or excess)
        print("full", full, "excess traces", excess, "links with pairs", pairs,
              "rows with edges", marked)
    for q in range(2, 8):
        switches(q)
    for p in range(1, 5):
        d = set(range(2*p-1))
        feasible = [s for s in subs(d) if all(s & a for a in combinations_as_sets(d, p))]
        assert all(s & t for s, t in product(feasible, repeat=2))
    print("switch and contact-only tests passed")


def combinations_as_sets(d, p):
    return map(frozenset, combinations(d, p))


if __name__ == "__main__":
    main()
