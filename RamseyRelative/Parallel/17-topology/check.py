"""Finite controls for README.md. Pure Python, assertions required."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter


def edges(line):
    return {tuple(map(int, pair)) for pair in line.split()}


def subsets(n):
    return [frozenset(i for i in range(n) if (m >> i) & 1) for m in range(1 << n)]


def free(g, x):
    return not any(a in x and b in x for a, b in g)


def check_sites(line):
    g = edges(line)
    assert not any(all(e in g for e in combinations(t, 2)) for t in combinations(range(7), 3))
    f = [x for x in subsets(7) if free(g, x)]
    assert max(map(len, f)) == 3
    print(line, "triples", *sorted("".join(map(str, sorted(x))) for x in f if len(x) == 3))
    return f


def templates():
    six = check_sites("01 02 03 14 25 36 45 46")
    seven = check_sites("03 04 13 14 23 24 05 16 56")
    check_sites("02 15 16 24 25 34 35 46")
    check_sites("01 02 13 16 24 25 34 35 46")
    check_sites("01 02 03 24 35 16 46")
    for rank, x in product((2, 3), subsets(7)):
        def passed(graph):
            return all(x & t for t in graph if len(t) == rank)

        if rank == 2 and {1, 2, 3, 5, 6} <= x and x & {0, 4}:
            assert passed(six)
        if rank == 3 and ({1, 3, 5} <= x or {1, 2, 6} <= x or {2, 5} <= x):
            assert passed(six)
        y, t, a, b, v, e, d = (i in x for i in range(7))
        if (rank == 2 and a and b and d and e) or (rank == 3 and (a or b) and (d or e)):
            assert passed(six) == ((y or v) if rank == 2 else
                                   ((a or d or t) and (b or e or t)))
        a, b, t, y, v, r, s = (i in x for i in range(7))
        if (rank == 2 and a and b and (y or v)) or (rank == 3 and (a or b)):
            common = (y and v and t) if rank == 2 else (y or v)
            ok = (common or (r and s))
            if rank == 3:
                ok = ok and (t or b or r) and (t or a or s)
            assert passed(seven) == ok
    print("two templates, 128 hit masks at each rank")


def alternating(positive, negative, forbidden):
    reached = {(x, 0) for x in forbidden}
    todo = list(reached)
    while todo:
        x, k = todo.pop()
        if k and x in forbidden:
            return True
        for a, b in (positive, negative)[k]:
            if x not in (a, b):
                continue
            nxt = (a + b - x, 1-k)
            if nxt not in reached:
                todo.append(nxt)
                reached.add(nxt)
    return False


def check_walks():
    domain = subsets(4)
    count = bad = 0
    for pattern in product((0, 1, 2), repeat=6):
        pairs = list(combinations(range(4), 2))
        pos, neg = [{e for e, i in zip(pairs, pattern) if i == k} for k in (1, 2)]
        covers = [x for x in domain if free(neg, x) and all(x.intersection(e) for e in pos)]
        if not covers:
            continue
        for x in domain:
            fails = not any(t.isdisjoint(x) for t in covers)
            assert fails == alternating(pos, neg, x)
            count += 1
            bad += fails
    print("signed four-label graphs with forbidden sets", count, "infeasible", bad)


# A contact type uses -1 absent, 0 plus, 1 minus and 2 bare, in a,a',c,c' order.
pairs = [((0, 2), (1, 3)), ((0, 3), (1, 2))]


def has(q, w, s):
    return q[w] in (s, 2)


def covers(q, s, e):
    return not any(has(q, w, s) for w in e)


def valid(q):
    if any(q[i] != -1 for i in (0, 1)) and any(q[i] != -1 for i in (2, 3)):
        if 2 in q:
            return False
    for s, matching in enumerate(pairs):
        for a, c in matching:
            if q[a] == q[c] == 1-s:
                return False
    return True


def possible(q, s, w, u):
    if has(q, u, s):
        return False
    if has(q, w, s):
        return True
    return q[w] == 1-s and q[u] == -1 and not has(q, w ^ 1, s)


def cost(q, s):
    if not any(covers(q, s, e) for e in pairs[s]):
        return set()
    return {s*4+w for m in pairs[s] for w, u in [m, m[::-1]] if possible(q, s, w, u)}


def both(q):
    return cost(q, 0) | cost(q, 1)


pat = [q for q in product((-1, 0, 1, 2), repeat=4) if valid(q)]


def good(contacts):
    return all(any(covers(q, s, e) for q in contacts) for s in range(2) for e in pairs[s])


def fmt(q):
    return ''.join('+-b.'[x] for x in q)


def check_cycle():
    order = (0, 4, 6, 2, 1, 5, 7, 3)
    triples = [set((order+order)[i:i+3]) for i in range(8)]
    for q in pat:
        assert all(len(cost(q, s)) <= 2 for s in (0, 1))
        assert len(both(q)) <= 2 or both(q) in triples
    print("link incidence types", len(pat), "directions", sorted(Counter(len(both(q)) for q in pat).items()))
    hist, sharp = Counter(), []
    for q, r in combinations_with_replacement(pat, 2):
        uncovered = set(order) - both(q) - both(r)
        assert len(uncovered) >= 2
        if len(uncovered) == 2:
            i, j = sorted(map(order.index, uncovered))
            assert j-i in (1, 4, 7)
        if good((q, r)):
            hist[len(uncovered)] += 1
            if len(uncovered) == 2:
                assert j-i == 4
                sharp.append((fmt(q), fmt(r), sorted(uncovered)))
    print("two bare, both pairs can be hit per sign, uncovered", sorted(hist.items()))
    print("two remaining (type, type, direction indices)", sharp)


def packing():
    # Abstract nine-label input from Seven §3 and 06 §5.  No host inference.
    g = edges("03 04 05 08 13 17 23 24 28 36 56 57 68 78")
    ind = [x for x in subsets(9) if free(g, x)]
    assert max(map(len, ind)) == 4
    tops, nears = [[x for x in ind if len(x) == k] for k in (4, 3)]
    a, b, d, e, p = [frozenset(map(int, s)) for s in ("25", "46", "125", "146", "37")]

    def hit(u, family):
        return all(u & h for h in family)

    def lab(u):
        return "".join(map(str, sorted(u))) or "-"

    def first(u, v):
        return next(((x, y) for x in u for y in v if not x & y), None)

    assert all(hit(r, tops) for r in (a, b, d, e))
    assert all(hit(r, nears) for r in (a | b, d | e, a | d | p, b | e | p))
    for x, z in ((a, b), (b, a), (d, e), (e, d)):
        outside = [r for r in ind if not r & (x | z)]
        assert not any(hit(r, tops) for r in outside)
        counts = Counter(repeat=0, split=0)
        witnesses = {}
        supports = set()
        for y, v in product(outside, repeat=2):
            u = y | v
            if not hit(u, tops):
                continue
            supports.add(u)
            counts["ordered"] += 1
            counts["overlap"] += int(bool(y & v))
            family = ([h for h in tops if not h & y or not h & v]
                      + [h for h in nears if not h & u])
            pool = [r for r in ind if hit(r, family)]
            rs = [r for r in pool if not r & x]
            pair = first(rs, rs)
            if pair is not None:
                counts["repeat"] += 1
                witnesses.setdefault("repeat", (y, v, *pair))
            for t in ind:
                if t & u:
                    continue
                counts["middle"] += 1
                both_lists = [r for r in pool if hit(r | t, tops)]
                pair = first([r for r in both_lists if not r & x and hit(r | t | z, nears)],
                             [r for r in both_lists if not r & z and hit(r | t | x, nears)])
                if pair is not None:
                    counts["split"] += 1
                    witnesses.setdefault("split", (y, v, t, *pair))
        print("anchors", lab(x), lab(z), "supports", len(supports), sorted(counts.items()))
        for kind, row in witnesses.items():
            print(" ", kind, *map(lab, row))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    templates()
    check_walks()
    check_cycle()
    packing()
