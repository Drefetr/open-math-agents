"""Finite regression checks for ComplementRows.md, no graph enumeration."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from cut_rewiring import powers, edge, safe, conflicts


def sample():
    # Blocker systems with singletons, an odd cycle, and disjoint pairs.
    pairs = {edge(0, 1), edge(2, 3), edge(4, 5)}
    cycle = {edge(i, (i+1) % 5) for i in range(5)}
    for system in (pairs, cycle, cycle | {frozenset({5})}):
        V = frozenset.union(*system)
        def tau(R):
            return min(len(Z) for Z in powers(R)
                       if all(Z & e for e in system if e <= R))
        cover = {R: tau(R) for R in powers(V)}
        for R, rank in cover.items():
            assert sum(cover[R-{v}] < rank for v in R) <= 2*rank
        for q in [F(1, 5), F(1, 3), F(1, 2), F(4, 5), F(1)]:
            expected = sum(q**len(R)*(1-q)**len(V-R)*a for R, a in cover.items())
            assert expected >= q*q*cover[V]
            if system == pairs:
                assert expected == q*q*cover[V]


def prefixes(n):
    # Branch over mutually intersecting labels, using positive weights.
    labels = [s for s in powers(range(n)) if 0 < len(s) < n]
    def weight(s):
        k = min(len(s), n-len(s))
        return F(2*k-1, n*k*comb(n, k))
    def best(family):
        if not family:
            return F(0)
        first, rest = family[0], family[1:]
        if all(first & a for a in rest):
            return weight(first)+best(rest)
        return max(best(rest), weight(first)+best([s for s in rest if s & first]))
    for k in range(1, n):
        family = [s for s in labels if len(s) <= k]
        assert best(family) <= F(k*k, n*n)
    assert sum(map(weight, labels)) < 2


def installation():
    # Ten triangles at x. Centre deficit 9. All link pairs keep their tips.
    x = 20
    link = [edge(2*i, 2*i+1) for i in range(10)]
    symbols = [0, 0, 1, 1, 2, 2]*2 + [0, 1, 1, 2, 2, 0, 0, 1]
    all_types = {0, 1, 2}
    labels = dict(enumerate([{0}, {1}, {1, 2}, {0, 2}, {0, 1}, {0, 1}]
                            + [all_types]*5, 21))
    site_edges = {edge(i, j) for i, j in combinations(labels, 2)
                  if not labels[i] & labels[j]}
    assert not any(all(edge(i, j) in site_edges for i, j in combinations(B, 2))
                   for B in combinations(labels, 3))
    independent = safe(set(labels), site_edges)
    for k in (1, 2, 3):
        bound = max(len(S) for S in independent if all(len(labels[i]) <= k for i in S))
        assert bound == k*k
    rows = {i: {v for v, a in enumerate(symbols) if a in A}
            for i, A in labels.items()}
    assert all(sum(e <= rows[i] for e in link) >= len(A)**2 for i, A in labels.items())
    rows[x] = set(range(20))
    edges = set(link) | site_edges | {edge(i, v) for i in rows for v in rows[i]}
    triangles = {e | {i} for i, row in rows.items() for e in link if e <= row}
    bare = {edge(i, v) for i, row in rows.items() for v in row if (v ^ 1) not in row}
    assert conflicts(set(range(32)), edges) == site_edges | triangles | bare
    # Maximize separately on each link edge given sites and centre.
    def optimum(S):
        def local(e):
            return max(len(B) for B in powers(e)
                       if not any(B & rows[i] and not e <= rows[i] for i in S)
                       and not any(B == e and e <= rows[i] for i in S))
        return len(S)+sum(local(e) for e in link)
    assert max(optimum(S | A) for S in independent for A in [set(), {x}]) == 20
    assert len(labels) == 11


def dense_and_induced():
    # Exact expectation under the second mode on a cubic bipartite graph.
    V = set(range(6))
    graph = {edge(i, j) for i in range(3) for j in range(3, 6)}
    p = 3
    q = F(1, 2*p)
    expected = 0
    for S in powers(V):
        active = {e for e in graph if e <= S}
        isolated = sum(all(not (e & f) for f in active-{e}) for e in active)
        cover = min(len(A) for A in powers(S) if all(e & A for e in active))
        assert isolated <= cover
        expected += q**len(S)*(1-q)**(len(V)-len(S))*isolated
    assert expected == len(graph)*q**2*(1-q)**(2*p-2)
    assert expected >= F(len(graph), 16*p*p)

    # A saturated hub plus a residual cycle.
    graph = {edge(0, i) for i in range(1, 8)}
    graph |= {edge(i, i+1 if i < 12 else 1) for i in range(1, 13)}
    chosen = set()
    loads = [0]*13
    for e in sorted(graph, key=lambda pair: sorted(pair)):
        if all(loads[v] < p for v in e):
            chosen.add(e)
            for v in e:
                loads[v] += 1
    remain = {v for v in range(13) if loads[v] < p}
    reduced = {e for e in graph if e <= remain}
    assert reduced <= chosen
    covered, matching = set(), set()
    for e in reduced:
        if not e & covered:
            matching.add(e)
            covered.update(e)
            for f in reduced:
                if f & e:
                    covered.update(f)
    ends = set().union(*matching)
    assert {e for e in graph if e <= ends} == matching
    assert len(covered) <= 2*p*len(matching)
    assert all(e & covered for e in reduced)


if __name__ == "__main__":
    dense_and_induced()
    sample()
    for width in (3, 4, 5):
        prefixes(width)
    installation()
    print("Sampling, prefix weights, 11-site installation and induced matching checks passed.")
