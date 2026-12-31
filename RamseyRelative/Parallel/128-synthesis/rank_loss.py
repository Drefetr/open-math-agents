"""Exact finite controls for RankLoss.md, with fresh intrinsic conflicts."""
from fractions import Fraction
from itertools import combinations
from math import comb
from cut_rewiring import safe, edge, powers, conflicts


def tail(n, good, keep, target):
    return Fraction(sum(comb(good, i)*comb(n-good, keep-i)
                        for i in range(max(target, 0), min(good, keep)+1)),
                    comb(n, keep))


def verify(vertices, edges):
    subsets = powers(vertices)
    intrinsic = {v: safe(v, {e for e in edges if e <= v}) for v in subsets}
    rank = {v: max(map(len, ls)) for v, ls in intrinsic.items()}
    u = max(subsets[1:], key=lambda v: Fraction(len(v)**2, rank[v]**3))
    for a in powers(u):
        assert len(a)**2*rank[u]**3 <= len(u)**2*rank[a]**3
    nontrivial = tested = gains = 0
    for host in {frozenset(vertices), u}:
        c = rank[host]
        prices = {j: min(len(host-v) for v in powers(host) if rank[v] <= c-j)
                  for j in range(1, c+1)}
        for y in [frozenset()]+[frozenset([x]) for x in host]:
            remainder = host-y
            choices = intrinsic[remainder]
            tops = [s for s in choices if not any(s < t for t in choices)]
            bad = conflicts(remainder, {e for e in edges if e <= remainder})
            for x in choices:
                if len(x) >= c:
                    continue
                cross = [z-x for z in bad if z & x]
                p = next(a for a in powers(remainder-x) if all(z & a for z in cross))
                v = remainder-x-p
                for a in powers(v):
                    assert all((s | x) in choices for s in intrinsic[a])
                for j in range(len(x)+1, c+1):
                    fam = [s for s in tops if x <= s and len(s) >= c-j+1+len(x)]
                    for h in range(2):
                        reps = []
                        for s in fam:
                            if all(len(s-t) > h for t in reps):
                                reps.append(s)
                        assert all(any(len(s-t) <= h for t in reps) for s in fam)
                        for r in range(len(v)+1):
                            tested += 1
                            cost = len(host-v)+r
                            prob = tail(len(v), min(c-len(x), len(v)), len(v)-r,
                                        c-j+1-h)
                            if cost < prices[j]:
                                assert len(reps)*prob >= 1
                                nontrivial += int(prob < 1)
                            if len(reps)*prob < 1:
                                good = next(frozenset(a) for a in combinations(v, len(v)-r)
                                            if all(len(t.intersection(a)) < c-j+1-h
                                                   for t in reps))
                                assert rank[good] <= c-j
                                gains += int(bool(reps) and r > 0 and prob > 0)
    return tested, nontrivial, gains


if __name__ == "__main__":
    tri = {edge(0, 1), edge(1, 2), edge(2, 0)}
    assert edge(0, 1) in safe(range(3), tri)
    assert edge(0, 1) not in safe(range(2), {edge(0, 1)})
    cases = [
        (6, {edge(i, i+3) for i in range(3)}),
        (7, {edge(i, (i+1) % 7) for i in range(7)}),
        (6, tri | {edge(i, i+3) for i in range(3)}),
        (7, tri | {edge(1, 3), edge(2, 3), edge(3, 4), edge(4, 5), edge(5, 6)}),
        (7, {edge(0, i) for i in range(1, 7)}),
    ]
    totals = tuple(map(sum, zip(*(verify(set(range(n)), e) for n, e in cases))))
    assert min(totals) > 0
    print("Tests, nontrivial price bounds, positive-tail deletion witnesses:", totals)
