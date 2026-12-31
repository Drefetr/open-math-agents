"""Finite checks for IntegratedReturns.md, without an asymptotic oracle."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, exp, log, pi, sqrt
from cut_rewiring import conflicts, edge, powers


def beta(j, m, a, b):
    # Integral of p^(j-2) (1-p)^(m-j) on [a,b], expanded exactly except logs.
    def term(h):
        if h == 0:
            return log(b/a)
        return (b**h-a**h)/h
    return sum((-1)**i*comb(m-j, i)*term(i+j-1) for i in range(m-j+1))


def check(v, g, u, s, y):
    bad = conflicts(v, g)
    assert not any(all(edge(i, j) in g for i, j in combinations(t, 2))
                   for t in combinations(v, 4))
    choices = [t for t in powers(u) if not any(e <= t for e in bad)]
    c = max(map(len, choices))
    assert s in choices
    ranks = {w: max(len(t) for t in choices if t <= w) for w in powers(u)}
    price = [min(len(u-w) for w in ranks if ranks[w] <= c-j) for j in range(c+1)]
    o = u-s-y
    covers = {}
    for i in s:
        rows = [e-{i} for e in bad if i in e and e <= o | {i}]
        covers[i] = min((z for z in powers(o) if all(z & r for r in rows)), key=len)
    a, b = F(1, 9), F(2, 5)
    count = 0
    for owners in powers(s)[1:]:
        m = len(owners)
        lhs = paid = 0
        for selected in powers(owners):
            d = len(selected)
            tips = {x for x in o if any(len(e) == 3 and x in e and
                                        e <= selected | {x} for e in bad)}
            blocks = set().union(*(covers[i] for i in selected))
            left = o-tips-blocks
            assert ranks[frozenset(left)] <= c-d
            assert price[d] <= len(u-left)
            for t in choices:
                if t <= left:
                    assert t | selected in choices
                    count += 1
            weight = beta(d, m, a, b)
            lhs += weight*price[d]
            paid += weight*(len(s)+len(y)+sum(len(covers[i]) for i in selected)+len(tips))
        bound = (len(s)+len(y))*(1/a-1/b) + sum(len(covers[i]) for i in owners)*log(b/a)
        bound += sqrt(pi)*m*c/(2*sqrt(1-float(b)**2))
        assert lhs <= paid+1e-8 and paid <= bound+1e-8
    return count


def probability():
    # Missing every edge on a cycle. Overlaps rule out multiplying hit rates.
    for n in range(4, 10):
        cycle = {edge(i, (i+1) % n) for i in range(n)}
        independent = [s for s in powers(range(n)) if not any(e <= s for e in cycle)]
        for p in [F(1, 12), F(1, 3), F(2, 5)]:
            miss = sum(p**len(s)*(1-p)**(n-len(s)) for s in independent)
            assert miss >= (1-p*p)**len(cycle)
            assert miss >= exp(-float(p*p*n*n/(4*(1-p*p))))-1e-12


def weights():
    for m in range(2, 28):
        for j in range(2, m+1):
            assert comb(m, j)*beta(j, m, F(0), F(1)) == F(m, j*(j-1))
    # A synthetic increasing sequence with nonmonotone jumps.
    seq = [0]
    for i in range(1, 81):
        seq.append(seq[-1]+1+(i*i % 13))
    for low, high in [(16, 55), (32, 80)]:
        for j in range(2, low):
            total = sum(seq[i]-seq[i-j] for i in range(low, high+1))
            assert total == sum(seq[high-j+1:high+1])-sum(seq[low-j:low])
            assert total >= j*(seq[high-j+1]-seq[low-1])


if __name__ == "__main__":
    weights()
    probability()
    # Shared tips, two-outsider triangle, bare contact and a supporting
    # vertex outside the frozen region. Recomputing bareness would spoil S.
    v = set(range(10))
    s = {0, 1, 2, 3}
    g = {edge(0, 1), edge(1, 2), edge(2, 3), edge(2, 9), edge(3, 9),
         edge(0, 4), edge(1, 4), edge(2, 4), edge(1, 5), edge(2, 5),
         edge(3, 6), edge(3, 7), edge(6, 7), edge(0, 8)}
    u = v-{9}
    assert edge(2, 3) in conflicts(u, {e for e in g if e <= u})
    print("Frozen returns:", sum(check(v, g, u, s, y) for y in powers({4, 6, 8})))
    print("Integrated bills, correlated misses, beta weights and telescoping passed.")
