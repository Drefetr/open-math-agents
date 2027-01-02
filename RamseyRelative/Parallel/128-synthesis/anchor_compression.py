"""Small regressions for group compression, including changing support."""
from itertools import combinations
from random import Random

from repeated_opening import links, safe


def subsets(S):
    for k in range(len(S)+1):
        for R in combinations(S, k):
            yield set(R)


def exercise(E, B, groups, forest):
    D = set.union(*groups)
    G = links(E, D | B)
    c = max(len(T)+sum(not T & d for d in groups)
            for T in subsets(D | B) if safe(T, G))
    # Each oriented edge points from a nonroot to its parent.
    roots = D-set(forest)
    rows = {x: {v for v in B if frozenset((x,v)) in G} for x in D}
    rows.update({x: rows[x] | rows[y] for x,y in forest.items()})
    F = [(x,y) for x,y in E if x in B and y in B]
    F += [(x,v) for x in D for v in rows[x]]
    allsites = links(F, B | D)
    exact, frozen = [], []
    for K in subsets(roots):
        J = links(F, (B | D)-K)
        true = all(len(U) <= c-len(groups)
                   for U in subsets((B | D)-K) if safe(U, J))
        keep, conservative = True, True
        for T in subsets(B):
            if not safe(T, allsites):
                continue
            assert safe(T, G)
            avail = {x for x in D if safe(T | {x}, G)}
            active = {x for x in D if safe(T | {x}, allsites)}
            assert active <= avail
            assert all(forest[x] in avail for x in active-roots)
            g = sum(bool(avail & d) for d in groups)
            sigma = c-len(groups)-len(T)-len(avail)+g
            assert sigma >= 0
            b = len(avail)-len(active-roots)
            P = active & roots
            need = max(0, g-sigma-(b-len(P)))
            loses = any(e <= T and tips <= K for e,tips in allsites.items())
            assert loses == (not safe(T, J))
            if len(K & P) < need:
                conservative = False
                if not loses:
                    keep = False
        assert keep == true
        if keep:
            exact.append(len(K))
        if conservative:
            frozen.append(len(K))
    return min(exact), min(frozen)


def selectors():
    for w in range(2, 6):
        for r in range(1, w+1):
            costs = []
            for K in subsets(set(range(w))):
                # Exact maximum by fixing selected labels. All private
                # edge and leaf choices are independent once they are fixed.
                scores = []
                for X in subsets(set(range(w))-K):
                    scores.append(len(X)+sum(i not in X or j not in X
                        for i,j in combinations(range(w), 2))
                        +sum(i not in X for i in range(r,w)))
                if max(scores) <= w*(w-1)//2+w-r:
                    costs.append(len(K))
            assert min(costs) == r


def partial():
    # Collapse one two-point group, retaining a singleton and a two-point
    # group. The smaller template is C5 with two anchors.
    rng = Random(71)
    D, B = {0, 1}, set(range(2, 7))
    Q = {7, 8, 9}
    for _ in range(18):
        E = [(5,6)] + [(x,y) for x in range(5) for y in (5,6)
                       if rng.random() < .5]
        F = E+[(7,2),(7,3),(7,4),(8,3),(8,4),(9,2),(8,9)]
        G = links(E, D | B)
        c = max(len(T)+sum(not T & d for d in [D,{2},{3,4}])
                for T in subsets(D | B) if safe(T,G))
        for K in subsets(D):
            J = links(F, (D | B | Q)-K)
            actual = max(len(T) for T in subsets((D | B | Q)-K) if safe(T,J))
            bound = True
            for T in subsets(B):
                if not safe(T,J):
                    continue
                allowed = {q for q in Q if safe(T | {q}, J)}
                demand = len(allowed)-int({8,9} <= allowed)
                P = {x for x in D if safe(T | {x},G)}
                sigma = c-1-len(T)-demand-max(0,len(P)-1)
                if len(P & K) < int(bool(P))-sigma:
                    bound = False
            assert bound == (actual <= c-1)


def run():
    assert exercise(['xa','xb','ab','aq','qy'],set('abq'),[set('xy')],{}) == (1,2)
    rng = Random(527)
    B = set(range(4,8))
    for _ in range(60):
        # Arbitrary exterior edges on a four-cycle and random rows.
        E = [(4,5),(5,6),(6,7),(7,4)]
        E += [(x,v) for x in range(4) for v in B if rng.random() < .4]
        forest = {}
        for x,y in [(0,1),(2,3)]:
            X = {v for u,v in E if u == x}
            Y = {v for u,v in E if u == y}
            if not any((u in X and v in Y) or (v in X and u in Y) for u,v in E):
                forest[x] = y
        exercise(E,B,[{0,1},{2,3}],forest)
    selectors()
    partial()
    print("60 two-group hosts, 72 partial installations, support-sensitive omission and selector prices passed.")


if __name__ == "__main__":
    run()
