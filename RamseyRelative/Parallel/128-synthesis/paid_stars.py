"""Checks for PaidStars.md. Run with assertions enabled."""
from itertools import combinations
from fractions import Fraction
from cut_rewiring import powers, edge, conflicts


def output():
    # Each module is an edge with tip x and optionally a private tip.
    x = -1
    q = set(range(5))
    cycle = {edge(i, (i+1) % 5) for i in q}
    inds = [i for i in powers(q) if not any(e <= i for e in cycle)]
    pairs = [i for i in inds if len(i) == 2]
    assert len(pairs) == 5
    modules = []
    old, contacts = set(), set()
    for i in range(15):
        u, v, t = 10+3*i, 11+3*i, 12+3*i
        part = {u, v}
        old.update([edge(u, v), edge(x, u), edge(x, v)])
        if i < 11:
            part.add(t)
            old.update([edge(t, u), edge(t, v)])
        if i in range(1, 11):
            a, b = sorted(pairs[(i-1)//2])
            contacts.update([edge(a, u), edge(b, v)])
        modules.append(part)
    V = {x}.union(*modules)
    paid = {10, 11}

    def ranks(sites, attach, pay):
        deleted = paid if pay else set()
        vertices = (V | q) - deleted
        edges = {e for e in old | cycle | (contacts if attach else set())
                 if e <= vertices}
        bad = conflicts(vertices, edges)
        assert all(e in bad for e in edges if e & q)
        assert not any(len(t) == 3 and t & q for t in bad)
        assert not any(all(edge(a,b) in edges for a in t)
                       for t in bad if len(t)==3 for b in vertices-t)
        # Condition on x and the sites. The remaining constraints separate.
        assert all(sum(bool(e & part) for part in modules) <= 1 for e in bad)
        def score(fixed):
            return len(fixed) + sum(
                max(len(s) for s in powers(part-deleted)
                    if not any(e <= s | fixed for e in bad))
                for part in modules)
        return [score(sites), score(sites | {x})]

    c, through = ranks(set(), False, False)
    assert (c, through) == (30, 27)
    assert max(ranks({0}, True, False)) == c+1
    assert max(ranks(pairs[0], False, True)) == c+1
    assert all(max(ranks(i, True, False)) <= c for i in pairs)
    assert max(max(ranks(i, True, True)) for i in inds) == c
    assert len(q)-len(paid) == 3


def shared_neighbours():
    # Exact two-side success under fully correlated outside suppression.
    for a in range(2, 10):
        p = Fraction(1, 16*a)
        for i in range(2, a+1):
            expected = (1-p)**a * (1 - 2*(1-p/2)**i + (1-p)**i)
            prob = 0
            for marked in powers(range(a)):
                weight = p**len(marked)*(1-p)**(a-len(marked))
                if marked:
                    continue  # complete bipartite graph
                for active in powers(range(i)):
                    if active:
                        prob += weight*p**len(active)*(1-p)**(i-len(active))*(
                            1-Fraction(2, 2**len(active)))
            assert prob == expected and prob >= Fraction(i*i, 10000*a*a)


if __name__ == "__main__":
    output()
    shared_neighbours()
    print("Actual graph, two payment ranges and shared-neighbour trials passed.")
