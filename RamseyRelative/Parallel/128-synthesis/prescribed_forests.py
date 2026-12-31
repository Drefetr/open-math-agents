"""Local tests for PrescribedForests.md. No Ramsey tables."""
from itertools import combinations
from random import Random
from cut_rewiring import powers


def optimum(n, options):
    # Each option joins two labels and consumes a set of ports.
    states = {(tuple(range(n)),frozenset())}
    for a,b,ports in options:
        new = states.copy()
        for blocks,used in states:
            if ports & used or blocks[a]==blocks[b]:
                continue
            lo,hi = sorted((blocks[a],blocks[b]))
            new.add((tuple(lo if x==hi else x for x in blocks),used|ports))
        states = new
    rank = max(n-len(set(g)) for g,_ in states)
    essential = set.intersection(*(set(u) for g,u in states if n-len(set(g))==rank))
    return rank,essential


def check(bags, rows, links):
    # One compatible family per bag. The first label is the anchor.
    n = sum(map(len,bags))
    internal = [[(i,j,{x}) for x in row for i,j in combinations(row[x],2)]
                for row in rows]
    all_options = sum(internal,[])
    for (u,v),choices in links.items():
        all_options += [(bags[u][0],bags[v][0],{x,y}) for x,y in choices]
    actual,_ = optimum(n,all_options)

    def solve(u):
        children = [v for a,v in links if a==u]
        score = 0
        local = internal[u].copy()
        for v in children:
            best,forced = solve(v)
            score += best
            local.extend((bags[u][0],bags[v][0],{x}) for x,y in links[u,v]
                         if y not in forced)
        best,forced = optimum(n,local)
        return score+best,forced

    def cut(z):
        available = sum((any(x not in z and y not in z for x,y in choices)
                         for choices in links.values()),0)
        for opts in internal:
            blocks = list(range(n))
            for i,j,ps in opts:
                if not ps & z and blocks[i]!=blocks[j]:
                    available += 1
                    blocks = [blocks[i] if a==blocks[j] else a for a in blocks]
        return available+len(z)

    ports = set().union(*rows)
    assert actual==solve(0)[0]==min(cut(z) for z in powers(ports))
    return n-1-actual


def cycle(m):
    # Two ports per label. One twist in an even circuit.
    edges = []
    for i in range(m):
        for t in range(2):
            edges.append((i,(i+1)%m,{(i,t),((i+1)%m,t^(i==0))}))
    # Here demand edges may form a cycle, so track demand IDs, not a forest.
    states = {(frozenset(),frozenset())}
    for i,j,ports in edges:
        states |= {(s|{i},used|ports) for s,used in states if i not in s and not used&ports}
    assert max(len(s) for s,_ in states)==m-1
    assert all(any(len(s)==m-1 and i not in s for s,_ in states) for i in range(m))


if __name__=='__main__':
    rng = Random(151)
    hist = {}
    for _ in range(100):
        bags,rows,links = [],[],{}
        for i in range(rng.randint(2,4)):
            a = sum(map(len,bags))
            bag = list(range(a,a+rng.randint(1,3)))
            bags.append(bag)
            rows.append({(i,t):rng.sample(bag,rng.randint(1,len(bag)))
                         for t in range(rng.randint(1,2))})
            if i:
                u = rng.randrange(i)
                links[u,i] = [(x,y) for x in rows[u] for y in rows[i] if rng.randrange(2)]
        k = check(bags,rows,links)
        hist[k] = hist.get(k,0)+1
    print('joint shortages',hist)
    cycle(6)
    cycle(8)
    print('cycle checks passed')
