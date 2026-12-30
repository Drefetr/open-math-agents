"""Regression checks for CoupledSeparators.md, using only the standard library.

The proofs in the note are symbolic. These checks test the local implications
on small graphs and set systems without any Ramsey numbers or first failures.
"""
from itertools import combinations, product
from fractions import Fraction
from math import comb


def subsets(s):
    return [frozenset(t) for k in range(len(s)+1) for t in combinations(s,k)]


def graph_checks():
    # Separator labels 0,1 and two anticomplete pieces.
    V=frozenset(range(5))
    Z=frozenset([0,1])
    pieces=[frozenset([2,3]),frozenset([4])]
    allowed=[frozenset(e) for e in combinations(V,2)
             if not all(set(e)&p for p in pieces)]
    count=returns=forced=0
    for E in subsets(allowed):
        triangles=[t for t in subsets(V) if len(t)==3 and
                   all(frozenset(e) in E for e in combinations(t,2))]
        if any(all(frozenset(e) in E for e in combinations(u,2))
               for u in combinations(V,4)):
            continue
        count+=1

        def safe_sets(U):
            tri=[t for t in triangles if t<=U]
            bare=[e for e in E if e<=U and not any(e<=t for t in tri)]
            return [s for s in subsets(U) if not any(f<=s for f in tri+bare)]

        def neighbours(T):
            return {y for y in V if any(frozenset([x,y]) in E for x in T)}

        safe=safe_sets(V)
        for B in subsets(Z):
            for P in pieces+[V-Z]:
                for T in subsets(P):
                    if T and B|T in safe:
                        R=V-P-(neighbours(T)-B)
                        assert all(S|T in safe for S in safe_sets(R))
                        returns+=1

        for p in Z:
            H=V-{p}
            family=safe_sets(H)
            tops=[s for s in family if len(s)==max(map(len,family))]
            for row in subsets(H):
                if any(e<=row for e in E):
                    continue
                for q in H:
                    link=neighbours({q})&H
                    if not all(e&row for e in E if e<=link):
                        continue
                    if not all(x in row for x in link if not neighbours({x})&link):
                        continue
                    assert all(q in s for s in tops if not s&row)
                    forced+=1
    return count,returns,forced


def shortage_checks():
    # Each piece has a menu consisting of two rows, specified by states hit.
    states=frozenset(range(3))
    menus=list(combinations(subsets(states),2))
    checked=0
    for left,right in product(menus, repeat=2):
        hits=[a|b for a,b in product(left,right)]
        for Q in subsets(states):
            if any(Q<=h for h in hits):
                continue
            if not all(any(Q-{q}<=h for h in hits) for q in Q):
                continue
            active=[(a|b)&Q for a,b in (left,right) if (a|b)&Q]
            for r in range(1,len(active)+1):
                for group in combinations(active,r):
                    assert len(set().union(*group))>r
            checked+=1
    return checked


def interval_checks():
    # After removing the anchor, enumerate positive weights plus zeros.
    def test(n,d):
        labels=[s for s in subsets(range(n)) if len(s)>d]
        w={}
        def visit(j,total):
            assert total<=1
            if j==len(labels):
                return 1
            A=labels[j]
            r=len(A)
            used=sum(v for s,v in w.items() if s<=A)
            count=0
            for x in range(max(0,r-d-used)+1):
                w[A]=x
                count+=visit(j+1,total+Fraction(x,(r-d)*comb(n,r)))
            del w[A]
            return count
        return visit(0,Fraction())
    return sum(test(n,d) for n in range(1,5) for d in range(n))


if __name__=='__main__':
    print('Graphs, returns, forcing tests',graph_checks())
    print('Minimal shortages',shortage_checks())
    print('Interval weight tables',interval_checks())
