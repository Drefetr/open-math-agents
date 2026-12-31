"""Finite checks for LogSlack.md. Run with assertions enabled."""
from itertools import combinations
from fractions import Fraction
from math import log, expm1, ceil
from cut_rewiring import edge, powers, safe


def paths(n, t):
    N = set(range(n))
    options = {(i, v) for i in range(n-t) for v in N}
    aux = {edge(o, o[1]) for o in options}
    aux.update(edge(o, p) for o,p in combinations(options, 2)
               if o[0] == p[0] or o[1] == p[1])
    graph = {edge(-1,v) for v in N}
    for i, (u,v) in enumerate(aux):
        a,b = n+2*i, n+2*i+1
        graph.update([edge(u,a), edge(a,b), edge(b,v)])
    vertices = N | options | {-1} | set(range(n,n+2*len(aux)))
    adj = {v:set() for v in vertices}
    for v,w in graph:
        adj[v].add(w)
        adj[w].add(v)
    assert all(not adj[v] & adj[w] for v,w in graph)
    assert adj[-1] == N
    P = len(aux)
    # Optimize internally on each path, then over all option subsets.
    subsets = powers(options)
    for D in powers(N):
        ans = max(len(D)+len(A)+P-sum(e <= (A | D) for e in aux)
                  for A in subsets)
        assert ans == P+len(D)+min(n-t,n-len(D))
    if len(vertices) <= 16:
        choices = safe(vertices, graph)
        assert max(map(len,choices)) == P+n
        assert max(len(s) for s in choices if -1 in s) == P+1+n-t
        assert {s & N for s in choices if -1 not in s and len(s)==P+n} == {
            D for D in powers(N) if len(D)>=t}


def coverage():
    # Exact law on C5 and a graph with completely shared neighbourhoods.
    for V, edges in [(set(range(5)), {edge(i,(i+1)%5) for i in range(5)}),
                     (set(range(6)), {edge(i,j) for i in range(3)
                                      for j in range(3,6)})]:
        adj = {v:{w for w in V if edge(v,w) in edges} for v in V}
        a = max(map(len, adj.values()))
        p = Fraction(1,16*a)
        law = {}
        for marks in powers(V):
            row = frozenset(v for v in marks if not adj[v] & marks)
            assert all(not e <= row for e in edges)
            law[row] = law.get(row,0)+p**len(marks)*(1-p)**(len(V)-len(marks))
        assert sum(law.values()) == 1
        for I in safe(V,edges):
            if not I:
                continue
            miss = sum(w*z for S,w in law.items() for T,z in law.items()
                       if not I & S & T)
            single = sum(w for S,w in law.items() if not I & S)
            assert single <= miss
            assert -log(float(miss)) >= len(I)/(10000*a*a)


def finite_bounds():
    # Bound (4) termwise in log space using binom(v,k) <= (ev/k)^k.
    # b=1/10000 follows from the two explicit estimates in Section 2
    # (split at i/a^2=1024).
    a, b = 4, 1/10000
    d = 10**22
    B = d*d
    m, r = d//2, d//4
    h = ceil(20*a*a*log(B)/b)
    q = -expm1(-b/(a*a))
    ell = int(q*r/4)
    assert h <= d/4 and ell+h-1 < q*r/2
    logF = q*r/32
    assert log(m)+logF-q*r/8 < -log(2)
    slope = 1+log(m)-b*r/(a*a)
    assert slope < 0
    assert log(m)+r*(1+log(B/r))+h*slope < -log(2)
    for t in (2**10, 2**20, 2**40):
        s = (t.bit_length()-1)//2
        n, d = t*t, t-1+s
        assert (s+1)*t <= n-t and s*(s+1) <= d
        assert n >= t*2**(s+1)


if __name__ == "__main__":
    paths(2,1)
    paths(4,2)
    paths(5,3)
    coverage()
    finite_bounds()
    print("Path projection, shared suppression, finite slack and obstruction checks passed.")
