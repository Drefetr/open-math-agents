"""Local checks of the subpartition formula in RootedPaths.md."""
from random import Random
from itertools import combinations
from boundary_forests import partitions
from cut_rewiring import powers


def check(p, first, labels, links):
    # -1 is the root. A link is a possible first step for a colour.
    cuts = [(tuple(map(frozenset,parts)),z)
            for u in powers(range(p)) for parts in partitions(list(u))
            for z in powers(range(first))]
    def slack(active):
        def bill(parts,z):
            def pays(y,s):
                return any(s & b and (s-b or active[y]-z) for b in parts)
            return len(parts)-len(z)-sum(pays(y,s) for y,s in enumerate(labels))
        return max(bill(*c) for c in cuts)
    k = slack(links)
    chosen = [set(xs) for xs in links]
    for y,options in enumerate(links):
        for x in sorted(options):
            chosen[y].remove(x)
            if slack(chosen)>k:
                chosen[y].add(x)
    assert sum(map(len,chosen))==len(set().union(*chosen))

    # Direct dynamic program over forest components and used first steps.
    def direct(active):
        states = {(tuple(range(p+1)),frozenset())}
        for b,xs in zip(labels,active):
            moves = [(i,j,frozenset()) for i,j in combinations(b,2)]
            moves += [(i,-1,frozenset({x})) for i in b for x in xs]
            updated = states.copy()
            for groups,used in states:
                for i,j,extra in moves:
                    if groups[i]==groups[j] or used & extra:
                        continue
                    lo,hi = sorted([groups[i],groups[j]])
                    updated.add((tuple(lo if a==hi else a for a in groups),used|extra))
            states = updated
        return min(len(set(g))-1 for g,u in states)
    assert direct(links)==direct(chosen)==k
    return k


if __name__=='__main__':
    # Two labels competing for one first step, then an internal connector.
    assert check(2,1,[{0},{1}],[{0},{0}])==1
    assert check(2,1,[{0},{1},{0,1}],[{0},{0},set()])==0
    # A shared root neighbour cannot also be spent between columns.
    assert check(3,1,[{0},{1},{2}],[{0},{0},{0}])==2
    # A common connector and two competing root routes, plus a spare
    # first step. Keeping only the wrong activation loses connectivity.
    assert check(3,2,[{0,1},{1},{2}],[{0,1},{0,1},{0}])==0
    assert check(3,2,[{0,1},{1},{2}],[{1},{0},{0}])==1
    rng = Random(151)
    histogram = {}
    for _ in range(100):
        p,x,y = rng.randrange(1,5),rng.randrange(1,4),rng.randrange(1,7)
        s = [set(rng.sample(range(p),rng.randint(1,p))) for i in range(y)]
        a = [set(rng.sample(range(x),rng.randint(0,x))) for i in range(y)]
        k = check(p,x,s,a)
        histogram[k] = histogram.get(k,0)+1
    print('forest shortages',histogram)
