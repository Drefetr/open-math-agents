"""Independent replay of Witnesses.json and local switch/selector controls."""
from itertools import combinations, product
from json import loads
from pathlib import Path

if not __debug__:
    raise RuntimeError("run without -O")
cert = loads(Path(__file__).with_name("Witnesses.json").read_text())


def subsets(items):
    seq = list(items)
    for j in range(len(seq) + 1):
        for choice in combinations(seq, j):
            yield set(choice)


def link():
    edges = []
    for cycle, signs in [("01234", "01010"), ("05678", "10101")]:
        for x, y, sign in zip(cycle, cycle[1:] + cycle[0], signs):
            edges.append(({int(x), int(y)}, int(sign)))
    assert len(cert["failed"]) == 512 and len(cert["removable"]) == 10
    masks = {}
    for m, j in enumerate(cert["failed"]):
        assert 0 <= j < 10
        side = [{x for x in range(9) if (m >> x) % 2 == s} for s in (0, 1)]
        ends, sign = edges[j]
        assert ends <= side[sign]
        masks[m] = [{i for i, (e, c) in enumerate(edges) if c == s and e <= side[s]}
                    for s in (0, 1)]
    for i, m in enumerate(cert["removable"]):
        assert set.union(*masks[m]) == {i}
    # Check every assignment after every single omission, including the
    # fixed private edge at each dropped endpoint and the opposite miss.
    counts = [0]*10
    for m, pair in masks.items():
        bad = set.union(*pair)
        if len(bad) != 1:
            continue
        i, = bad
        counts[i] += 1
        e, s = edges[i]
        U = {x for x in range(9) if (m >> x) % 2 == s}
        V = set(range(9)) - U
        def sees(x, A, colour):
            return any(c == colour and x in f and f & A for f, c in edges)
        assert all(sees(x, V, 1-s) for x in e)
        for h in e:
            R = U - {h}
            assert sees(h, R, s)
            assert any(c != s and h in f and not f & R
                       and all(sees(z, R, s) for z in f) for f, c in edges)
    # Independent enumeration of all rows on the link on each side.
    rows = []
    for s in (0, 1):
        count = 0
        for A in subsets(range(9)):
            if any(c == s and e <= A for e, c in edges):
                continue
            assert any(c != s and not e & A for e, c in edges)
            count += 1
        rows.append(count)
    print("link assignments", len(masks), "removal masks", cert["removable"])
    print("all removal counts", counts, "independent link rows", rows)


def tree():
    # Balanced binary splits on ten ordered triangle labels.
    def branches(leaves):
        if len(leaves) == 1:
            return []
        j = len(leaves)//2
        a, b = leaves[:j], leaves[j:]
        return [(set(a), set(b))] + branches(a) + branches(b)
    pairs = branches(list(range(10)))
    assert len(pairs) == 9
    for chosen in subsets(range(10)):
        slots = sum(not (l & chosen and r & chosen) for l, r in pairs)
        assert slots + len(chosen) == 9 + bool(chosen)
    print("selector leaf subsets", 2**10)


# A three-vertex core checks the mechanism locally. The only edge in F
# is xy within the core. Use integers 0,1,2 for x,y,a. The other vertices
# are independent twin classes. A class has uniform external incidences.
def toy():
    core = {0, 1, 2}
    marker = {0: 0, 1: 1, 3: 2}
    I = set(range(4))
    group = {i: {f"t{i}", f"e{i}"} for i in I}
    T = {f"t{i}" for i in I}
    W = {v: 1 for v in core | T}
    b, c = 12, 51
    for i in I:
        W[f"e{i}"] = b
    patterns = [{i for i in I if p & (1 << i)} for p in range(16)]
    assert len(cert["toy_sets"]) == 15
    for p, P in enumerate(patterns[:-1]):
        # T is the star from the leaf t2 to the three markers.
        witness = set(cert["toy_sets"][p])
        admissible = [A for A in subsets(P) if 2 not in A or len(A) == 1]
        assert witness in admissible
        assert len(witness) == max(map(len, admissible))
        W[p, 0] = W[p, 1] = 1
        W[p, 2] = c - b*len(P) - len(witness) - 2
        assert W[p, 2] > 0
    s = sum(W.values())
    k = s+3
    sw = {(i, bit): f"s{i}{bit}" for i in I for bit in (0, 1)}
    for name in sw.values():
        W[name] = k
    C = 4*k+c
    V = set(W)
    adj = {v: set() for v in V}

    def add(u, v):
        assert u != v
        adj[u].add(v)
        adj[v].add(u)

    for u, v in combinations(core, 2):
        add(u, v)
    for i, v in marker.items():
        add(v, f"t{i}")
        add("t2", f"t{i}")
    for i in I:
        add(sw[i, 0], sw[i, 1])
        for v in group[i]:
            add(v, sw[i, 0])
    for p, P in enumerate(patterns[:-1]):
        t = min(I-P)
        for v in core:
            label = p, v
            add(label, v)
            for g in group[t]:
                if g not in adj[v]:
                    add(label, g)
            for i in I:
                add(label, sw[i, int(i not in P)])
    triangles = [{u, v, w} for u, v, w in combinations(V, 3)
                 if v in adj[u] and w in adj[u] & adj[v]]
    assert triangles == [core]
    assert not (adj["e0"] & adj["e1"])
    B = adj[2] - core
    assert not any(adj[v] & B for v in B)

    def size(A):
        return sum(W[v] for v in A)

    def safe(A):
        return not core <= A and all(not (adj[v] & A) for v in A-core)

    def independent(A, keep_xy):
        return 2 not in A and safe(A) and not (keep_xy and {0, 1} <= A)

    # Missing any switch or using both ends after one switch erasure.
    assert 3*k+s+2 < C
    tested = [0, 0]
    branches = dict(full=0, proper=0, swap=0, fallback=0)
    full = {sw[i, 1] for i in I} | {f"e{i}" for i in I} | {0, 1, "t2"}
    assert size(full) == C and independent(full, False)
    for p, P in enumerate(patterns):
        shores = {sw[i, int(i in P)] for i in I}
        blocked = set.union(*(adj[x] for x in shores))
        active = V - blocked - shores
        # Direct enumeration uses actual adjacencies, including the added
        # chord test. At equality all selected twin classes must be full.
        assert not active & set(sw.values())
        best = 0
        for A in subsets(active):
            Q = A | shores
            if not safe(Q):
                continue
            best = max(best, size(Q))
            for keep in (0, 1):
                if independent(Q, keep) and size(Q) == C:
                    tested[keep] += 1
                    # A full class contains its designated chord endpoint.
                    assert Q & B or {"e0", "e1"} <= Q
        assert best == C
        if P == I:
            branches["full"] += 1
            continue
        t = min(I-P)
        Z = {(p, v) for v in core}
        base = shores | {f"e{i}" for i in P} | {f"t{i}" for i in cert["toy_sets"][p]}
        assert size(base | Z) == C and independent(base | Z, True)
        # If a switch is touched, Z is disjoint from the proposal.
        assert all(Z <= adj[sw[i, int(i not in P)]] for i in I)
        # Otherwise only these contacts can affect the exceptional cases.
        # Include both x,y in the probe domain. The triangular toy lacks
        # the full unsatisfiable link, so the fallback is conditional on
        # having the missed xy, tested separately on the pentagons.
        domain = Z | group[t] | {0, 1}
        for A in subsets(domain):
            if not independent(A, False) or not A & group[t]:
                continue
            out = base | Z
            case = "proper"
            if A & Z:
                v = marker[t]
                assert A & Z == {(p, v)}
                if v == 2:
                    assert P == {0, 1, 2} and not A & {"e3"}
                    if A & {0, 1}:
                        continue
                    out = full
                    case = "fallback"
                else:
                    out = out - {(p, v)} | {v}
                    case = "swap"
            assert size(out) == C and not out & A
            assert independent(out, case != "fallback")
            branches[case] += 1
    assert all(branches.values()) and all(tested)
    print("triangle toy order", size(V), "cap", C, "patterns", len(patterns))
    print("old maxima by xy absence/presence", tested, "branch tests", branches)


if __name__ == "__main__":
    link()
    tree()
    toy()
