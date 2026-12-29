"""Two independent checks of Example.md. No dependencies or external input."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("run without -O")


def labels(word, i):
    return {c + str(i) for c in word}


def pairs(S):
    return {frozenset(p) for p in combinations(S, 2)}


def graph():
    # First description. Build forbidden pairs and triples explicitly.
    E = set()
    tips = set("zw01234567")
    sides = ["abcdef", "ABCDEF"]
    for g in tips:
        E.update(pairs(["x", "y", g]))
    for i in [1, 2]:
        cycle = "aAfFdDbBeEcCa"
        for a, b in zip(cycle, cycle[1:]):
            E.update(pairs(labels(a + b, i)))
        for ab in ["ab", "cd", "ef", "AB", "CD", "EF"]:
            E.update(pairs(labels(ab, i)))
    for tip, a, b in [("w", "a1", "b1"), ("z", "E1", "F1")]:
        for t in [[tip, a, b], ["x", tip, a], ["y", tip, b]]:
            E.update(pairs(t))
    qs = ["cdAB", "efCD", "abEF"]
    rows = list(product(sides, qs)) + [(qs[0], s) for s in sides]
    for j, (a, b) in enumerate(rows):
        for v in labels(a, 1) | labels(b, 2):
            E.add(frozenset((str(j), v)))
    return E


def forbidden(E):
    vertices = set().union(*E)
    triangles = [frozenset(t) for t in combinations(vertices, 3) if pairs(t) <= E]
    assert all(pairs(q) - E for q in combinations(vertices, 4))
    bare = E - set().union(*(pairs(t) for t in triangles))
    return set(triangles), bare


def star_contacts():
    return {frozenset((s, t + "2")) for s, leaves in [("z", "aE"), ("w", "bF")]
            for t in leaves}


def first():
    G = graph()
    V = set().union(*G)
    H = G - {frozenset("xy")}
    F = star_contacts()
    assert not F & H
    tg, bg = forbidden(G)
    th, bh = forbidden(H)
    tf, bf = forbidden(H | F)
    assert th == tf and bf == bh | F
    assert (len(G), len(tg), len(bg)) == (145, 68, 24)
    assert (len(H), len(th), len(bh)) == (144, 58, 28)
    marked = G - bg
    reached = {"x"}
    for _ in V:
        reached |= set().union(*(p for p in marked if p & reached))
    assert reached == V
    old = set("xyzw01234567")
    # All independent supports on each bare cycle, retaining the full
    # oversize threshold with h=10. Smaller supports lose more for h>10.
    def supports(i):
        vertices = labels("abcdefABCDEF", i)
        return [set(t) for r in range(13) for t in combinations(vertices, r)
                if not pairs(t) & bg]

    c1, c2 = supports(1), supports(2)
    assert len(c1) == len(c2) == 322
    full = [a | b for a, b in product(c1, c2) if 10 * (len(a) + len(b)) + 12 > 122]
    assert len(full) == 4 and all(len(s) == 12 for s in full)
    answer = []
    for triangles, bare in [(tg, bg), (th, bh), (tf, bf)]:
        over = set()
        best = 0
        for s in full:
            for r in range(13):
                for z in combinations(old, r):
                    w = s.union(z)
                    if any(t <= w for t in triangles | bare):
                        continue
                    best = max(best, 120 + r)
                    if r > 2:
                        over.add(frozenset(w))
        answer.append((best, over))
    # In the quotient, adding a contact to a label joins every clone.
    # The separate test below covers the specified one-clone additions.
    assert [m for m, _ in answer] == [122, 123, 122]
    assert len(answer[1][1]) == 4
    print("quotient G,H edges/triangles/bare 145/68/24 144/58/28")
    print("cycle supports 322 x 322, full orientations 4, h=10 maxima 122 123 122")
    return G, answer[1][1]


def second():
    # Direct neighbourhood encoding, with a separate list of all core rows.
    names = list("xyzw01234567")
    sides = ["abcdef", "ABCDEF"]
    N = {v: set() for v in names}
    for i in [1, 2]:
        for c in "abcdefABCDEF":
            N[c + str(i)] = set()
    rows = ["aE", "bF", "EF", "ab", "abcdef", "abcdef", "abcdef",
            "ABCDEF", "ABCDEF", "ABCDEF", "cdAB", "cdAB"]
    rows2 = ["", "", "", "", "cdAB", "efCD", "abEF", "cdAB", "efCD", "abEF",
             "abcdef", "ABCDEF"]
    for p, a, b in zip(names, rows, rows2):
        N[p] = (set(names if p in "xy" else "xy") - {p}) | labels(a, 1) | labels(b, 2)
    for i in [1, 2]:
        for u, row in zip("abcdefABCDEF",
                          ["bAC", "aDB", "dEC", "cFD", "fBE", "eAF",
                           "Baf", "Abe", "Dca", "Cdb", "Fec", "Efd"]):
            v = u + str(i)
            N[v] = labels(row, i) | {p for p in names if v in N[p]}
    assert all(u != v and u in N[v] for u in N for v in N[u])
    E = {frozenset((u, v)) for u in N for v in N[u]}

    def safe(w):
        for a in w:
            for b in N[a] & w:
                common = N[a] & N[b]
                if not common or common & w:
                    return False
        return True

    def masks(i):
        # Enumerate all masks, including sizes over six.
        vs = sorted(labels("abcdefABCDEF", i))
        best = []
        for m in range(1 << len(vs)):
            S = {v for k, v in enumerate(vs) if (m >> k) & 1}
            if safe(S) and len(S) >= 6:
                best.append(S)
        assert len(best) == 2 and all(len(s) == 6 for s in best)
        return best

    def high():
        over = set()
        for a, b in product(masks(1), masks(2)):
            # The two copies are anticomplete. A safe core subset works
            # precisely when safe with each copy separately.
            for m in range(1 << len(names)):
                if m.bit_count() < 3:
                    continue
                q = {v for k, v in enumerate(names) if (m >> k) & 1}
                if safe(q | a) and safe(q | b):
                    over.add(frozenset(q | a | b))
        return over

    assert not high()
    N["x"].remove("y")
    N["y"].remove("x")
    over = high()
    expect = {frozenset(set("xy" + s) | labels(a, 1) | labels(b, 2))
              for s, a in zip("zw", sides) for b in sides}
    assert over == expect and set.intersection(*map(set, over)) == set("xy")
    assert all((N[p] | set().union(*(N[v] for v in N[p]))) == set(N) for p in "xy")
    for w in over:
        far = {frozenset((u, v)) for u, v in combinations(w, 2)
               if v not in N[u] and not N[u] & N[v]}
        tip, = w & set("zw")
        assert far == {frozenset((tip, t)) for t in w if t.endswith("2")}
        assert sum(p <= w for p in star_contacts()) == 1
    # Direct one-clone check in the expanded graph, with continuous
    # recomputation of the final common-neighbour sets.
    def copies(v):
        return [(v, j) for j in range(10 if len(v) == 2 else 1)]

    expanded = {u: {w for x in N[v] for w in copies(x)} for v in N for u in copies(v)}
    single = [(("z", 0), ("a2", 0)), (("z", 0), ("E2", 0)),
              (("w", 0), ("b2", 0)), (("w", 0), ("F2", 0))]
    for p, q in single:
        assert q not in expanded[p]
        expanded[p].add(q)
        expanded[q].add(p)
    assert len(expanded) == 252
    assert all(not expanded[p] & expanded[q] for p, q in single)
    assert all(sum(p[0] in w and q[0] in w for p, q in single) == 1 for w in over)
    print("independent adjacency check: four witnesses, K={x,y}, six far label pairs each")
    print("expanded H: 252 vertices, four single-clone contacts jointly bare")
    return E, over




def stopping():
    # Independently enumerate core choices against every possible pair
    # of full orientations after the modifications in the last section.
    G = graph() | pairs("ypq")
    for s in "zw":
        G.update(frozenset((s, t)) for t in labels("afdBE", 2))
    for p in [("a2", "E2"), ("d2", "B2"), ("a1", "f2"), ("E1", "f2")]:
        G.add(frozenset(p))
    for s in "pq":
        G.update(frozenset((s, t)) for t in labels("AceD", 1) | labels("AFDec", 2))
    V = set().union(*G)
    H = G - {frozenset("xy")}
    expected = {frozenset(set("xy" + z + v) | labels(a, 1) | labels(b, 2))
                for z, a in [("z", "abcdef"), ("w", "ABCDEF")]
                for b in ["abcdef", "ABCDEF"] for v in "pq"}
    for original, E in [(True, G), (False, H)]:
        T, B = forbidden(E)
        assert B == forbidden(graph())[1] | (
            set() if original else {frozenset((s, i)) for s in "xy" for i in "67"})
        N = {u: {v for v in V if frozenset((u, v)) in E} for u in V}
        far = {frozenset((a, b)) for a, b in combinations(V, 2)
               if a not in N[b] and not N[a] & N[b]}
        if original:
            assert all(f.isdisjoint("xpq") for f in far)
        core = "xyzw01234567pq"
        over = set()
        size = 0
        for a, b in product(["abcdef", "ABCDEF"], repeat=2):
            body = labels(a, 1) | labels(b, 2)
            # At h >= 12 missing a label cannot reach the threshold.
            for r in range(3, 15):
                for q in combinations(core, r):
                    w = frozenset(body.union(q))
                    viol = any(z <= w for z in T | B)
                    direct = any(not N[u] & N[v] or N[u] & N[v] & w
                                 for u in w for v in N[u] & w)
                    assert viol == direct
                    if not direct:
                        size = max(size, r)
                        if r > 3:
                            over.add(w)
        assert size == (3 if original else 4)
        assert over == (set() if original else expected)
        if not original:
            assert set.intersection(*map(set, over)) == set("xy")
            for w in over:
                target, = w & set("pq")
                assert pairs(w) & far == {frozenset(("x", target))}
            assert "p" in N["q"]
    print("two compulsory ends: eight witnesses, xp and xq conflict")


def arbitrary_rows():
    # Choose all nonempty triangle-free graphs up through order four.
    # Exact branch enumeration of safe sets reaching the target size.
    from check import graphs, bits, independent, maxima

    count = nw = 0
    for m in range(1, 5):
        for A, row in graphs(m):
            if any(row[u] & row[v] for u in row for v in bits(row[u])):
                continue
            count += 1
            top = maxima(independent(row, A))
            alpha = next(iter(top)).bit_count()
            k = max(1, m - alpha)
            targets = {a: "a" + str(a) for a in row}
            R = {"r" + str(i) for i in range(k)}
            guards = ["u"] + ["v" + str(a) for a in row]
            P = {"p" + str(i) for i in range(2 * len(guards))}
            V = set("xyz") | R | set(guards) | P | set(targets.values())
            G = pairs("xyz") | pairs(["x", "u"])
            G.update(frozenset((v, b)) for v in guards for b in R | P | {"z"})
            G.update(frozenset(("p" + str(2*i), "p" + str(2*i+1)))
                     for i in range(len(guards)))
            for a, t in targets.items():
                G |= pairs(["y", t, "v" + str(a)])
                G.update(frozenset((t, r)) for r in R)
                G.update(frozenset((t, targets[b])) for b in bits(row[a]))
            H = G - {frozenset("xy")}
            C = 2 + len(P) + k + alpha
            want = {frozenset(set("xyz") | R | P | {targets[b] for b in bits(T)})
                    for T in top}
            for E in [G, H]:
                T, B = forbidden(E)
                N = {u: {v for v in V if frozenset((u, v)) in E} for u in V}
                far = {frozenset((u, v)) for u, v in combinations(V, 2)
                       if v not in N[u] and not N[u] & N[v]}
                assert far == (set() if E == G else
                               {frozenset(("x", a)) for a in targets.values()})
                taboo = {v: [f - {v} for f in T | B if v in f] for v in V}
                order = sorted(V, key=lambda v: (-len(taboo[v]), v))
                found = set()

                def visit(i, S):
                    if len(S) + len(order) - i <= C:
                        return
                    if len(S) == C+1:
                        found.add(frozenset(S))
                        return
                    v = order[i]
                    if all(not q <= S for q in taboo[v]):
                        visit(i + 1, S | {v})
                    visit(i + 1, S)

                visit(0, set())
                assert found == (set() if E == G else want)
                if E == G:
                    assert all(not any(f <= w - {"x"} for f in T | B) for w in want)
            nw += len(want)
    print("realized rows, total intrinsic witnesses", count, nw)


if __name__ == "__main__":
    assert first() == second()
    stopping()
    arbitrary_rows()
