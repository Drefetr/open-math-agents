"""Direct controls for Balanced.md. Python 3.12, no dependencies."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("run without -O")


def subsets(V):
    for k in range(len(V) + 1):
        yield from map(frozenset, combinations(V, k))


def pairs(V):
    return {frozenset(t) for t in combinations(V, 2)}


def edges(s):
    return {frozenset(t) for t in s.split()}


def host(n):
    assert n in (23, 26, 27)
    P = "0123456789DE" if n == 27 else "01234567"
    P2 = {23: "ABCD", 26: "ABCDEF", 27: ""}[n]
    guards = "uvstST" if n == 27 else "uvst"
    special = {23: "", 26: "i", 27: "lk"}[n]
    V = frozenset("xyzwabr" + guards + P + P2 + special)
    assert len(V) == n
    G = set().union(*(pairs(t) for t in ["xyz", "xyw", "yab", "rab"]))
    G |= edges("ux uz uw vy vz vw va sb ta")
    for name in [P, P2]:
        G.update(frozenset(name[j:j+2]) for j in range(0, len(name), 2))
    G.update(frozenset((g, v)) for g in guards for v in P + "r")
    G.update(frozenset((g, v)) for g in "wst" for v in P2)
    if n == 27:
        G |= edges("Sb Ta zl lk kw ls lt kS kT l0 k2 zS zT ws wt")
    else:
        G |= edges("zs zt")
    if n == 26:
        G.update(frozenset(("i", v)) for v in "auv" + P2)
    base = "xyr" + P + P2
    tips = ("zw", "zk", "wl") if n == 27 else ("z",)
    expected = {frozenset(base + side + a) for side in tips for a in "ab"}
    return V, G, {23: 16, 26: 18, 27: 17}[n], expected


def neighbourhoods(V, E):
    N = {v: set() for v in V}
    for p in E:
        a, b = p
        N[a].add(b)
        N[b].add(a)
    return N


def forbidden(V, E):
    assert all(pairs(t) - E for t in combinations(V, 4))
    triangles = {frozenset(t) for t in combinations(V, 3) if pairs(t) <= E}
    bare = E - set().union(*(pairs(t) for t in triangles))
    return triangles, bare


def witnesses(V, E, k):
    """Enumerate by growing the selected set with freshly computed supports."""
    N = neighbourhoods(V, E)
    result = set()

    def grow(chosen, left):
        if len(chosen) == k:
            result.add(frozenset(chosen))
            return
        while len(left) + len(chosen) >= k:
            u, left = left[0], left[1:]
            if all((N[u] & N[v]) and not N[u] & N[v] & chosen for v in N[u] & chosen):
                grow(chosen | {u}, left)

    grow(set(), sorted(V, key=lambda v: (-len(N[v]), v)))

    # Independent dual enumeration: discard vertices from the full set
    # until it avoids every forbidden pair/triple, or becomes too small.
    tr, bare = forbidden(V, E)
    bad = sorted(tr | bare, key=lambda t: (len(t), sorted(t)))
    seen, dual = set(), set()

    def prune(rest):
        if len(rest) < k or rest in seen:
            return
        seen.add(rest)
        for t in bad:
            if t <= rest:
                for v in t:
                    prune(rest - {v})
                return
        dual.update(map(frozenset, combinations(rest, k)))

    prune(frozenset(V))
    assert result == dual
    return result


def minimum_covers(E):
    options = [C for C in subsets(set().union(*E)) if all(C & p for p in E)]
    return {C for C in options if len(C) == len(options[0])}


def peel(V, E, protected):
    """Implement a protected incidence peel and its reverse signing."""
    T, bare = forbidden(V, E)
    remaining = T.copy()
    stack = []
    while True:
        row = {}
        for t in remaining:
            for e in pairs(t) - protected:
                row.setdefault(e, []).append(t)
        choices = [e for e in row if len(row[e]) == 1]
        if not choices:
            break
        e = min(choices, key=sorted)
        t, = row[e]
        stack.append((e, t))
        remaining.remove(t)
    still = set().union(*(pairs(t) for t in remaining))
    signs = {e: -1 if e in protected - still else 0 for e in E}
    for e, t in reversed(stack):
        assert signs[e] == 0
        use = {signs[w] for w in pairs(t) - {e}} - {0}
        if len(use) == 1:
            signs[e] = -next(iter(use))
    for t in T:
        assert {signs[e] for e in pairs(t)} - {0} in (set(), {-1, 1})
    new = {e for e in E if signs[e] != 1}
    NT, NB = forbidden(V, new)
    assert bare <= NB and protected - still <= NB
    assert all(any(e <= t for e in NB) for t in T - NT)
    return new, remaining


def check_host(n):
    V, G, C, expect = host(n)
    H = G - edges("xy")
    N = neighbourhoods(V, G)
    _, bare = forbidden(V, G)
    marked = G - bare
    reached = {"x"}
    for _ in V:
        reached |= set().union(*(p for p in marked if p & reached))
    assert reached == V
    for E, want in [(G, set()), (H, edges("xa xb"))]:
        neighbours = neighbourhoods(V, E)
        assert {frozenset((a, b)) for a, b in combinations(V, 2)
                if b not in neighbours[a] and not neighbours[a] & neighbours[b]} == want
    assert not witnesses(V, G, C+1)
    assert witnesses(V, H, C+1) == expect
    assert all(not any(t <= w - {"x"} for t in set.union(*forbidden(V, G))) for w in expect)
    for s in "ab":
        assert witnesses(V, H | edges("x" + s), C+1) == {w for w in expect if s not in w}
    for s, D, cover in [("x", "yz yw", "y"), ("y", "xz xw ab av", "xa")]:
        D0 = {frozenset((a, b)) for a, b in combinations(N[s], 2)
              if b in N[a] and (N[a] & N[b]) - {s}}
        assert D0 == edges(D) and minimum_covers(D0) == {frozenset(cover)}
    Q = V - set("xya")
    ind = lambda U: {e for e in G if e <= U}
    lifts = witnesses(Q, ind(Q), C-1)
    assert lifts == {w - set("xy") for w in expect if "b" in w}
    h = {23: 1, 26: 1, 27: 2}[n]
    for family in [expect, lifts]:
        assert len(next(iter(minimum_covers({w & set("zw") for w in family})))) == h
    plus = V - set("xy")
    exposed = {frozenset((v, q)) for v in N["a"] & N["y"] & plus
               for q in N["a"] & N[v] & plus}
    assert exposed == edges("br vr vi" if n == 26 else "br vr")
    cost = len(next(iter(minimum_covers(exposed))))
    assert cost == (2 if n == 26 else 1)
    if cost == 1:
        assert not witnesses(plus - {"r"}, ind(plus - {"r"}), C-1)
    # Test both (15) and the fixed-cover contact edit.
    after, _ = peel(Q, ind(Q), edges("br"))
    assert not witnesses(Q, after, C-1)
    Y = {"z", "w"} if n == 27 else {"z"}
    R = plus - Y
    paid, _ = peel(R, ind(R), edges("ab av"))
    assert edges("ab av") <= forbidden(R, paid)[1]
    assert not witnesses(R, paid, C-1)
    print(n, C, len(expect), len(lifts), h, cost, 0)


def exchange():
    # One K2 and one K2,2 located on different rows. Permit repeated
    # supports and an additional private contact on each row.
    blocks = [("a", "b"), ("cd", "ef")]
    trials = 0
    for mates in ["bef", "bfe"]:
        partner = dict(zip("acd", mates))
        for support in product("01", repeat=3):
            label = dict(zip("acd", support))
            for extra in subsets(edges("g0 g1 j0 j1")):
                for U in subsets("acd"):
                    if not U:
                        continue
                    E = {frozenset((partner[u], label[u])) for u in U}
                    E |= {p for p in extra if ("g" in p and "a" in U)
                          or ("j" in p and "c" in U)}
                    for X in subsets(set().union(*E)):
                        if not all(X & edge for edge in E):
                            continue
                        for sides in product(*blocks):
                            W = frozenset("".join(sides) + "".join(support))
                            if W & X or (W & set("acd")) - U:
                                continue
                            trials += 1
                            for S, T in blocks:
                                if U & set(S):
                                    assert set(S) <= U and set(T) <= X
    print("surviving mixed-cover assignments", trials)


if __name__ == "__main__":
    print("order cap witnesses lifts tip-cost mixed-cost lifts-after-peel")
    for order in (23, 26, 27):
        check_host(order)
    exchange()
