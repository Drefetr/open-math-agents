"""Finite tests of BankReturns on actual links with recomputed supports."""
from itertools import combinations
from random import Random

from repeated_opening import links, safe, rank


def subsets(S):
    for i in range(len(S)+1):
        for a in combinations(S, i):
            yield set(a)


def records(G, u, B):
    for x in B:
        if G.get(frozenset((u, x))) == set():
            yield {x}
    for edge, tips in G.items():
        if edge <= B and u in tips:
            for z in tips & B:
                yield set(edge) | {z}


def check(edges, U, B):
    G = links(edges, U | B)
    table = {u: list(records(G, u, B)) for u in U}
    count = 0
    for X in subsets(B):
        H = links(edges, B-X)
        valid = [T for T in subsets(B-X) if safe(T, H)]
        for I in subsets(U):
            clear = all(X & R for u in I for R in table[u])
            assert clear == all(safe(T | I, G) for T in valid)
            count += 1
    # At every stall, all unfinished roots return together.
    cap = rank(G, U | B)
    for Y in (set(), {min(B)}):
        X = Y.copy()
        needs = {u: 1+u%2 for u in U}
        for u in U:
            for R in table[u]:
                if needs[u] and not R & X:
                    X.update(R)
                    needs[u] -= 1
        I = {u for u in U if needs[u]}
        assert len(X) <= len(Y)+3*sum(1+u%2 for u in U)
        assert rank(links(edges, B-X), B-X)+len(I) <= cap
    return count


def run():
    rng = Random(241)
    count = 0
    U, B = set(range(3)), set(range(3, 9))
    for _ in range(80):
        edges = {e for e in combinations(range(9), 2)
                 if e[1] >= 3 and rng.random() < .43}
        if any(set(combinations(K, 2)) <= edges for K in combinations(range(9), 4)):
            continue
        count += check(edges, U, B)
    assert count > 10000
    for k in (1, 3, 20):
        B = set(range(1, 2*k+2))
        edges = [(x, x+1) for x in range(2, 2*k+1, 2)]
        edges += [(u, x) for u in (0, 1) for x in B-{1}]
        G = links(edges, B | {0})
        R = list(records(G, 0, B))
        assert len(R) == k and all(1 in r for r in R)
        assert all(not tips for tips in links(edges, B-{1}).values())
    print(count, "joint accompaniment checks, stalls and shared tips passed")


if __name__ == "__main__":
    run()
