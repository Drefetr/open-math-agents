"""Finite checks for ExteriorTraces.md, using actual frozen conflicts."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers


def independent_sets(V, E):
    return [s for s in powers(V) if not any(e <= s for e in E)]


def test_mixed():
    # P4, C5 and a bare singleton in the link. Two exterior tips and
    # one bare pin allow every activation pattern. Vertex 9 is the centre.
    x = 9
    path, cycle, isolated = set(range(4)), set(range(4, 9)), {10}
    N = path | cycle | isolated
    O = {11, 12, 13}
    E = {edge(x, i) for i in N}
    E.update(edge(i, i+1) for i in range(3))
    E.update(edge(i, 4+(i-3) % 5) for i in cycle)
    E.update({edge(11, 1), edge(11, 2), edge(12, 4), edge(12, 5), edge(13, 0)})
    V = N | O | {x}
    bad = conflicts(V, E)
    assert not any(all(edge(i, j) in E for i, j in combinations(q, 2))
                   for q in combinations(V, 4))

    def legal(S):
        return not any(t <= S for t in bad)

    old = [S for S in powers(V) if legal(S)]
    c = max(map(len, old))
    d = c-max(len(S) for S in old if x in S)
    for U in powers(O):
        avail = {i for i in N if legal(U | {i})}
        active = {e for e in E if e <= avail and
                  any(e | {z} in bad for z in U)}
        completions = independent_sets(avail, active)
        assert set(completions) == {S for S in powers(N) if legal(U | S)}
        shore = {0, 2, 10}
        other = {1, 3}
        matched = {1, 2} if edge(1, 2) in active else set()
        free = (avail & shore)-matched
        a = max(map(len, completions))
        cycle_max = max(len(s & cycle) for s in completions)
        cycle_base = max(map(len, independent_sets(avail & cycle, E)))
        gap = cycle_max-cycle_base
        assert a == len(avail & other)+len(free)+cycle_max
        assert gap+len(free) >= d+1-(c-len(U)-a)
        # Every subcompletion stays bounded by the matching computed
        # before removing tips, even when the activated graph changes.
        for row in [s | part for s in powers(shore) for part in [set(), cycle]]:
            charge = len(row & free) + (gap if cycle <= row else 0)
            for S in completions:
                if S & row & shore or any(e <= S & row for e in E):
                    continue
                assert len(S) <= a-charge
    assert legal({1, 2}) and not legal({1, 2, 11})


def activated_cycle():
    # The activated and full-link losses can coexist. Check every
    # matching charge against every admissible completion.
    V = set(range(5))
    L = {edge(i, (i+1) % 5) for i in V}
    alpha = max(map(len, independent_sets(V, L)))
    for active in powers(L):
        completions = independent_sets(V, active)
        a = max(map(len, completions))
        loss, gap = len(V)-a, a-alpha
        assert loss+gap == 3
        for matching in powers(L):
            if len(set().union(*matching)) != 2*len(matching):
                continue
            for S in completions:
                if not any(e <= S for e in matching):
                    assert a-len(S) >= max(0, len(matching)-loss)
        if len(active) == 1:
            assert loss == 1 and gap == 2


def paths():
    # Optimize a single path with an entire tip group, then tensorize.
    for m in (2, 3, 6):
        X = 4
        tips = set(range(5, 5+m))
        V = tips | set(range(5))
        E = {edge(i, i+1) for i in range(3)} | {edge(X, i) for i in range(4)}
        E.update(edge(z, i) for z in tips for i in (1, 2))
        bad = conflicts(V, E)
        assert all(len(e) == 3 for e in bad)
        legal = [s for s in powers(V) if not any(e <= s for e in bad)]
        a = max(len(s) for s in legal if X not in s)
        b = max(len(s)-1 for s in legal if X in s)
        assert a == m+3 and b == m+2 and m*a-(1+m*b) == m-1
        tops = [s for s in legal if len(s) == a and X not in s]
        assert len(tops) == 2 and all(tips <= s for s in tops)
        for s in legal:
            if X not in s and not tips <= s and all(s | {z} not in legal for z in tips-s):
                assert a-len(s) >= m-1
        # Switching middle vertices is obstructed by common exterior tips.
        T, S = tops
        assert S & tips == T & tips
        assert all((T ^ S) | {z} in bad for z in tips)
        # On m copies, a matched difference has its own distinct tip.
        chosen = [{(i, v) for v in ((T ^ S) | {min(tips)})} for i in range(m)]
        assert len(set.union(*chosen)) == 3*m


if __name__ == "__main__":
    test_mixed()
    paths()
    activated_cycle()
    print("Conditional ranks, mixed charges, tip changes and common-tip control passed.")
