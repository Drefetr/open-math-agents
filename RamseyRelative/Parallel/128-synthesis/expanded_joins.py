"""Check projected matchings after clearing and the switch-bank separation."""
from itertools import combinations, product
from random import Random

from two_tables import subsets
from repeated_opening import links, rank, safe


def forbidden(G):
    return ({e for e in G if not G[e]} |
            {e | {w} for e in G for w in G[e]})


def samples():
    rng = Random(151)
    V = set(range(9))
    U, A, B = set(range(3)), {3, 4, 5}, {6, 7, 8}
    totals = [0, 0, 0, 0]
    for _ in range(180):
        edges = [e for e in combinations(V, 2) if rng.random() < .36]
        G = links(edges, V)
        if any(e <= L for L in G.values() for e in G):
            continue
        C = rank(G, V)
        bad = forbidden(G)
        cleared = [(x, y) for x, y in edges if not (x in A and y in B)]
        H0 = links(cleared, V-U)
        menu = [P for P in subsets(U) if safe(P, G)]
        for T in subsets(V-U):
            if not safe(T, H0) or len(T) < C-2:
                continue
            totals[0] += 1
            if not safe(T, G):
                totals[1] += 1
            prices = []
            for side in [A, B]:
                base = T-side
                assert safe(base, G)
                target = max(len(S) for S in subsets(U | base) if safe(S, G))
                best = 0
                for P in menu:
                    R = P | base
                    D = min((D for D in subsets(R) if safe(R-D, G)), key=len)
                    best = max(best, len(P)-len(D))
                    q = len(T)+len(P)-len(D)-C
                    if q <= 0:
                        continue
                    records = []
                    for e in bad:
                        if not e <= (T | P)-D:
                            continue
                        other = e & P or e-side
                        assert e & side and other
                        records.append(list(product(e & side, other)))
                    for proj in product(*records):
                        assert any(len({x for x, y in M}) == len({y for x, y in M}) == q
                                   for M in combinations(proj, q))
                        totals[2] += 1
                assert best == target-len(base)
                prices.append(best+len(T)-C)
            if min(prices) > 0:
                totals[3] += 1
                assert len(A & T) >= prices[0] and len(B & T) >= prices[1]
    assert all(totals)
    print("cleared selections, newly safe, matching checks, two positive prices", totals)


def control(k, K):
    m = k*k
    U = set(range(2*m))
    edges = [(i, i+m) for i in range(m)]
    opts = [[2*m+i*K+j for j in range(K)] for i in range(2*m)]
    t = 2*m*(K+1)

    def tree(nodes):
        nonlocal t
        if len(nodes) == 1:
            return []
        a, b = t, t+1
        t += 2
        L, R = nodes[:len(nodes)//2], nodes[len(nodes)//2:]
        edges.append((a, b))
        edges.extend((a, x) for x in L)
        edges.extend((b, x) for x in R)
        return [(a, b)]+tree(L)+tree(R)

    switches = [tree(bank) for bank in opts]
    for i in U:
        edges.extend((i, x) for x in opts[i])
    leaves, middle = set(), set()
    for j in range(K):
        for a, b in combinations(range(2*k), 2):
            middle.add(t)
            leaves.add(t+1)
            edges.append((t, t+1))
            edges.extend((t, opts[i][j]) for i in U if i//k in (a, b))
            t += 2
    V = set(range(t))
    X = set().union(*opts[:m])
    Y = set().union(*opts[m:])
    B = Y | middle
    G = links(edges, V)
    assert not any(G.values())
    C = 2*m*K+len(leaves)
    for i in U:
        for S in subsets(set(opts[i])):
            free = sum(any(all(frozenset((v, x)) not in G for x in S) for v in pair)
                       for pair in switches[i])
            assert len(S)+free == K-1+bool(S)
    for gone in subsets(middle) if len(middle) <= 12 else [set()]:
        if len(gone) >= K:
            continue
        H = links(edges, V-U-gone)
        for j in range(K):
            O = {bank[j] for bank in opts}
            if all(any(frozenset((x, z)) in H and frozenset((y, z)) in H
                       for z in middle-gone) for x, y in combinations(O, 2)):
                T = leaves | O
                for row in switches:
                    for e in row:
                        T.add(next(v for v in e if all(frozenset((x, v)) not in H for x in O)))
                assert len(T) == C and safe(T, H)
                break
        else:
            raise AssertionError("no intact batch")
    reset = [(u, v) for u, v in edges if not ({u, v} & X and {u, v} & B)]
    for i in range(m):
        reset.extend(product(opts[i], opts[i+m]))
    out = links(reset, V-U)
    assert not any(out.values())
    total = len(middle)
    for i in range(m):
        W = set(opts[i]+opts[i+m])
        for a in (i, i+m):
            W.update(set().union(*switches[a]))
        total += rank(links(reset, W), W)
    T = leaves | {bank[0] for bank in opts[:m]}
    for row in switches:
        for e in row:
            T.add(next(v for v in e if all(frozenset((x, v)) not in out for x in T)))
    assert len(T) == total == C-m and safe(T, out)
    print("groups, batches, cap before and after", k, K, C, total)


if __name__ == "__main__":
    samples()
    control(2, 2)
    control(2, 3)
    control(3, 2)
