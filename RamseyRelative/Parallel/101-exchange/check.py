"""Finite controls for the general proofs. Run with Python 3.12, assertions on."""
from collections import defaultdict
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("run without -O")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    q = mask
    while q:
        yield q
        q = (q - 1) & mask
    yield 0


def graphs(n):
    V = (1 << n) - 1
    edges = list(combinations(bits(V), 2))
    for mask in range(1 << len(edges)):
        N = {a: 0 for a in bits(V)}
        for i, (a, b) in enumerate(edges):
            if (mask >> i) & 1:
                N[a] |= b
                N[b] |= a
        yield V, N


def independent(N, P):
    return [A for A in subsets(P) if all(not N[a] & A for a in bits(A))]


def maxima(family):
    size = max(map(int.bit_count, family))
    return {A for A in family if A.bit_count() == size}


def slots(N, V):
    # Minimize the number of singles and matched-pair slots together.
    if not V:
        return []
    a = V & -V
    return min([[a | b] + slots(N, V ^ a ^ b)
                for b in [0, *bits(N[a] & V)]], key=len)


def bicliques(N, V):
    while V:
        a = V & -V
        right = N[a]
        if not right:
            return False
        left = N[right & -right]
        if left.bit_count() != right.bit_count():
            return False
        if any(N[v] != right for v in bits(left)) or any(N[v] != left for v in bits(right)):
            return False
        V &= ~(left | right)
    return True


def traces():
    ng = eq = checks = cubes = extra = 0
    for n in range(7):
        for V, N in graphs(n):
            if any(N[a] & N[b] for a in N for b in bits(N[a])):
                continue
            ng += 1
            ind = independent(N, V)
            top = maxima(ind)
            M = slots(N, V)
            exact = len(M) == next(iter(top)).bit_count()
            groups = defaultdict(list)
            for T in top:
                groups[tuple(s for s in M if not s & T)].append(T)
            if exact:
                eq += 1
                assert bicliques(N, V) == all(any(not T & I for T in top) for I in ind)
            for I in ind:
                for group in groups.values():
                    if all(T & I for T in group):
                        assert any(B.bit_count() <= 2 and all(B & T for T in group)
                                   for B in subsets(I))
                seen = set()
                for T in top:
                    if I & T:
                        continue
                    checks += 1
                    Q = sum(s for s in bits(I) if (N[s] & T).bit_count() == 1)
                    for B in subsets(I):
                        out = 0
                        for s in bits(B):
                            out |= N[s] & T
                        assert out.bit_count() >= B.bit_count()
                        if not B & ~Q:
                            assert out.bit_count() == B.bit_count()
                            cubes += 1
                        elif not exact or out.bit_count() != B.bit_count():
                            continue
                        else:
                            extra += 1
                        U = (T ^ out) | B
                        assert U in top and U & I == B and U not in seen
                        seen.add(U)
    print("triangle-free graphs, matching equality, missed traces, cube outputs, extra outputs")
    print(ng, eq, checks, cubes, extra)


def constraints(N):
    bare, tri = set(), set()
    for a in N:
        for b in bits(N[a]):
            common = N[a] & N[b]
            if not common:
                bare.add(a | b)
            for c in bits(common):
                tri.add(a | b | c)
    return bare, tri


def avoids(W, forbidden):
    return all(W & f != f for f in forbidden)


def fibres():
    # Enumerate every raw set in each host, then recompute the erased
    # constraints independently and recover the families by their exteriors.
    hosts = edges = raw_count = genuine = nonempty = supported = 0
    for V, N in graphs(6):
        bare, tri = constraints(N)
        if any(N[a] & N[b] & N[c] for t in tri for a, b, c in [tuple(bits(t))]):
            continue
        hosts += 1
        if not tri:
            continue
        safe = {W for W in subsets(V) if avoids(W, bare | tri)}
        size = max(map(int.bit_count, safe)) + 1
        sets = [W for W in subsets(V) if W.bit_count() == size]
        for x, y in combinations(N, 2):
            Z = N[x] & N[y]
            if not (y & N[x] and Z):
                continue
            edges += 1
            e = x | y
            H = dict(N)
            H[x] ^= y
            H[y] ^= x
            b, t = constraints(H)
            raw_forbid = bare | {q for q in tri if q & e != e}
            raw = {W for W in sets if avoids(W, raw_forbid)}
            witnesses = {W for W in sets if avoids(W, b | t)}
            L = sum(z for z in bits(Z) if any((z | s) in b for s in [x, y]))
            assert witnesses == {W for W in raw if not W & L}
            raw_count += len(raw)
            genuine += len(witnesses)
            if not raw:
                continue
            rows = [sum(a for a in bits(H[v] & ~H[u]) if (v | a) not in bare
                        and not H[a] & H[u]) for u, v in [(x, y), (y, x)]]
            A = rows[0] | rows[1]
            assert not rows[0] & rows[1]
            for R in {W & ~(e | Z | A) for W in raw}:
                base = R | e
                allowed = sum(a for a in bits(Z | A) if avoids(base | a, raw_forbid))
                P = allowed & A
                tails = maxima(independent(N, P))
                calc = {base | (Z & allowed) | T for T in tails}
                assert calc == {W for W in raw if W & ~(e | Z | A) == R}
                nonempty += int(bool(P))
                for row in rows:
                    bigger = sum(a for a in bits(row) if (R | a) in safe)
                    D = {a: sum(v for v in bits(N[a] & bigger) if R & N[a] & N[v])
                         for a in bits(bigger)}
                    supported += int(any(D.values()))
                    alpha = max(map(int.bit_count, independent(D, bigger)))
                    assert all((T & row).bit_count() == alpha for T in tails)
                for W in calc:
                    exterior = R & ~(N[x] | N[y])
                    assert all(N[a] & exterior for a in bits(A & ~W))
    print("K4-free six-vertex hosts, marked erasures, raw, genuine, nonempty pools, supported rows")
    print(hosts, edges, raw_count, genuine, nonempty, supported)


def chains():
    # Each label may carry neither, either or both pins. Test reachability
    # against brute force state assignments after each deletion.
    count = 0
    for V, N in graphs(4):
        if not any(all(not N[a] & S for a in bits(S)) and
                   all(not N[a] & (V ^ S) for a in bits(V ^ S)) for S in subsets(V)):
            continue
        for zero, one in product(subsets(V), repeat=2):
            for U in subsets(V):
                reach = U & zero
                for _ in N:
                    for a in bits(reach):
                        reach |= U & N[a]
                ok = any(not S & zero and not (U ^ S) & one and
                         all(not N[a] & (U ^ S) for a in bits(S)) for S in subsets(U))
                assert ok == (not reach & one)
                count += 1
    print("four-vertex bipartite graphs with pins and deletions", count)


if __name__ == "__main__":
    traces()
    fibres()
    chains()
