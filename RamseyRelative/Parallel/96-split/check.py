"""Finite controls for Split96. Run with Python 3.12, assertions enabled."""
from collections import Counter
from itertools import combinations, product

from clauses import conflict, formula


def subsets(A):
    items = tuple(A)
    for n in range(len(items)+1):
        for S in combinations(items, n):
            yield set(S)


def graph(V, E):
    G = {i: set() for i in V}
    for u, v in E:
        assert u != v
        G[u].add(v)
        G[v].add(u)
    return G


def forbidden(G):
    # Compute directly by common neighbours, including witnesses off the set.
    out = set()
    for u, v in combinations(G, 2):
        if v in G[u]:
            W = G[u] & G[v]
            if not W:
                out.add(frozenset((u, v)))
            for w in W:
                assert not (W & G[w]), "K4"
                out.add(frozenset((u, v, w)))
    return out


def safe(S, F):
    return all(not f <= S for f in F)


def literal(l, bits):
    return bool(bits[abs(l)-1]) == (l > 0)


def holds(C, bits):
    return all(literal(a, bits) or literal(b, bits) for a, b in C)


def build(R, P, T, rows):
    sites = list(product([None, *P], (0, 1)))
    H = {u: R[u] & T for u in T}
    for i, b in sites:
        c = (i, b)
        H[c] = set() if i is None else set(rows[c])
        for u in H[c]:
            H[u].add(c)
    for c, d in combinations(sites, 2):
        if c[1] != d[1] and (c[0] != d[0] or c[0] is None):
            assert H[c].isdisjoint(H[d])
            H[c].add(d)
            H[d].add(c)
    return H


def tiny(n, t, x, totals):
    V = set(range(n))
    P = tuple(range(t))
    X = set(range(n-x, n))
    T = V - set(P) - X
    for edges in subsets(combinations(V, 2)):
        R = graph(V, edges)
        if any(all(v in R[u] for u, v in combinations(Q, 2))
               for Q in combinations(V, 4)):
            continue
        F = forbidden(R)
        if not safe(set(P), F):
            continue
        totals["inputs"] += 1
        q = max(len(S) for S in subsets(R) if safe(S, F))
        key, C = formula(R, P, X)
        rawkey, C0 = formula(R, P, X, "raw")
        assert key == rawkey
        cert = conflict(key, C)
        if cert:
            arcs = {edge for a, b in C for edge in ((-a, b), (-b, a))}
            for path in cert:
                assert all(e in arcs for e in zip(path, path[1:]))
            p, r = cert
            assert p[0] == -p[-1] == r[-1] == -r[0]
            totals["conflicts"] += 1
        hit = False
        for bits in product((0, 1), repeat=len(key)):
            rows = {c: set() for c in product(P, (0, 1))}
            for (i, b, u), val in zip(key, bits):
                if val:
                    rows[i, b].add(u)
            if any(rows[i, 0] & rows[j, 1] for i in P for j in P if i != j):
                assert not holds(C, bits)
                continue
            totals["disjoint"] += 1
            H = build(R, P, T, rows)
            Q = forbidden(H)
            skip = {f for f in Q if len(f) == 2 and f <= T}
            K, D = formula(R, P, X, "support", skip)
            assert K == key
            exact = holds(D, bits)
            strong = holds(C, bits)
            if strong:
                hit = True
                assert exact and holds(C0, bits)
                totals["all"] += 1
            if exact:
                totals["exact"] += 1
            succeeds = True
            for S in subsets(H):
                if safe(S, Q):
                    lift = (S & T) | {i for i in P if (i, 0) in S or (i, 1) in S}
                    if not safe(lift, F):
                        succeeds = False
                        break
                    assert len(S) <= len(lift) + 1 <= q+1
            assert succeeds == exact
        assert hit == (cert is None)


def example():
    # R of order 23 in the paper, x and y are roots.
    D = {"a", "e", "bx", "dx", "by", "dy", "z", "rx", "ry"}
    V = {"x", "y", "c", "sx", "sy"} | D | {v+"'" for v in D}
    edges = [(v, v+"'") for v in D] + [("a'", "e'"), ("sx", "sy")]
    for i in "xy":
        b, d = "b"+i, "d"+i
        cycle = ["c", "a", b, d, "e"]
        edges.extend(zip(cycle, cycle[1:] + cycle[:1]))
        edges.extend((i, v) for v in cycle + ["s"+i])
        edges.extend(("r"+i, v) for v in (b, d))
        edges.extend(product(("a'", "e'"), (b+"'", d+"'")))
    edges.extend(product(["z"], ("a", "c", "e")))
    R = graph(V, edges)
    assert len(V) == 23 and sum(map(len, R.values())) == 92
    F = forbidden(R)
    assert R["x"] & R["y"] == {"a", "c", "e"}
    assert conflict(*formula(R, "xy", mode="raw")) is None
    assert conflict(*formula(R, "xy")) is not None
    # Independent from the slot argument. Search for 12 by include/exclude
    # in a hypergraph of forbidden sets, branching on a frequent label.
    def reaches(k, domain, forbidden_sets):
        if any(not f for f in forbidden_sets) or len(domain) < k:
            return False
        if not k or not forbidden_sets:
            return True
        v = Counter(u for f in forbidden_sets for u in f).most_common(1)[0][0]
        return (reaches(k-1, domain-{v}, {f-{v} for f in forbidden_sets}) or
                reaches(k, domain-{v}, {f for f in forbidden_sets if v not in f}))
    assert not reaches(12, V, F)
    assert reaches(11, V, F)
    T = V - {"x", "y"}
    count = 0
    for i, j in ("xy", "yx"):
        old = [{"c", u, "s"+j} | {v+"'" for v in D-{u}} for u in ("a", "e")]
        old.append({"c", "s"+j, "a'", "e'", "bx", "dx", "by", "dy",
                    "z'", "rx'", "ry'"})
        assert all(len(S) == 11 and safe(S, F) for S in old)
        for A in subsets(R[i] - {"c"}):
            # Only the two chosen sites are needed for the lower bound.
            H = {u: R[u] & T for u in T}
            H["site"] = A
            H["empty"] = set()
            for u in A:
                H[u].add("site")
            Q = forbidden(H)
            assert any(safe(S | {"site", "empty"}, Q) for S in old)
            count += 1
    assert count == 64
    print("counterexample: n=23 edges=46 cap=11, checked", count, "omitting rows")


def erasure_lemma():
    # Independent of formula(). Prescribe arbitrary U at the last vertex.
    V = set(range(5))
    v = 4
    J = V - {v}
    good = edited = 0
    for E in subsets(combinations(V, 2)):
        if any(set(combinations(Q, 2)) <= E for Q in combinations(range(5), 4)):
            continue
        G = graph(V, E)
        F = forbidden(G)
        A = G[v]
        D = {u: {w for w in G[u] & A if G[u] & G[w] & J} for u in A}
        for U in subsets(A):
            # States reachable by even and odd walks from U.
            even, odd = set(U), set()
            while True:
                sizes = len(even), len(odd)
                odd.update(w for u in even for w in D[u])
                even.update(w for u in odd for w in D[u])
                if sizes == (len(even), len(odd)):
                    break
            if even & odd:
                continue
            new_edges = [(v, u) for u in A-odd]
            erased = 0
            for u, w in E:
                if v in (u, w):
                    continue
                if {u, w} <= A and {u, w} & even and not G[u] & G[w] & J:
                    erased += 1
                else:
                    new_edges.append((u, w))
            H = graph(V, new_edges)
            Q = forbidden(H)
            assert all({v, u} in Q for u in U)
            assert all(safe(S, F) for S in subsets(V) if safe(S, Q))
            good += 1
            edited += int(erased > 0)
    print("one-site controls", good, "including erasures", edited)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    example()
    erasure_lemma()
    totals = Counter()
    for t in range(1, 5):
        for x in range(5-t):
            tiny(4, t, x, totals)
    tiny(5, 3, 0, totals)
    print("small controls", dict(sorted(totals.items())))
