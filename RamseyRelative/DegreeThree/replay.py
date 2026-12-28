"""Deterministic host controls for the degree-three lemmas. Standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
import sys

from links import bits, conflict, independent, solutions, subsets
from examples import verify
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Folding'))
from critical import augment
from glue import alpha, graph, simple_tf


def safe_rank(g,bare):
    @lru_cache(None)
    def go(s):
        for u in bits(s):
            if bare[u]&s:
                e = bare[u]&s
                return max(go(s^(1<<u)),go(s^(e&-e)))
            for w in bits(g[u]&s):
                e = g[u]&g[w]&s
                if e:
                    return max(go(s^(1<<u)),go(s^(1<<w)),go(s^(e&-e)))
        return s.bit_count()
    return go((1<<len(g))-1)


def star(g,h,k,v,w,t):
    y = g[w]&t
    force = y&(g[v]|(h[w]&k[w]))
    # Every edge in the link participates in a triangle, so no edge of
    # this induced link is bare. The second side is exactly the missing colour.
    assert all(not (h[a]&k[a]&y) for a in bits(y))
    sol = set(solutions(h,k,y,force))
    assert (conflict(h,k,y,force) is None)==bool(sol)
    return sol


def repair(h,t,A,B,C):
    if not A&~B:
        A,B = B,A
    ids = list(bits(t))
    z = len(ids)
    def change(s):
        return sum(1<<j for j,x in enumerate(ids) if s>>x&1)
    base = [change(h[x]) | (((B>>x)&1)<<z) for x in ids]+[change(B)]
    u = next(bits(change(A&~B)))
    result = augment(base,z,u,change(A))
    assert len(result)==t.bit_count()+5 and simple_tf(result) and alpha(result)<=C


def test(g,h,k,F,C,v,cnt):
    roots = list(bits(h[v]&F))
    assert len(roots)==3
    t = F & ~((1<<v)|h[v])
    b = C-1
    traces = [s for s in subsets(t) if independent(h,s)]
    rank = max(map(int.bit_count,traces))
    assert rank<=b
    cnt['degrees'] += 1
    if rank<b:
        return
    cnt['tight'] += 1
    tops = [s for s in traces if s.bit_count()==b]
    row = {x:h[x]&t for x in roots}
    old = set()
    for x,y in combinations(roots,2):
        a = row[x]|row[y]
        assert all(a&s for s in tops)
        if independent(h,a):
            old.add(a)
        cnt['pairs'] += 1
    marks = {}
    for x in roots:
        if not g[v]&g[x]:
            continue
        q = row[x]|(g[v]&g[x]&t)
        assert all(q&s for s in tops)
        cnt['spokes'] += 1
        marks[x] = star(g,h,k,v,x,t)
        if independent(h,q):
            old.add(q)
            assert q in marks[x]
        elif marks[x]:
            cnt['replaced'] += 1
        assert all(a&s for a in marks[x] for s in tops)
    both = old.union(*marks.values())
    before = len(both)
    for x,y in combinations(marks,2):
        if g[x]>>y&1:
            continue
        for a in marks[x]&marks[y]:
            cnt['coincide'] += 1
            assert max(s.bit_count() for s in traces if not s&a)<=b-2
            reduced = a&(a-1)
            assert a!=reduced and all(s&reduced for s in tops)
            both.add(reduced)
            repair(h,t,a,reduced,C)
    cnt['named'] += len(old)>=2
    cnt['stars'] += before>=2
    cnt['plus'] += len(both)>=2
    if len(both)>=2:
        a,d = sorted(both)[:2]
        repair(h,t,a,d,C)
    else:
        any_two = sum(all(s&a for s in tops) for a in traces)>=2
        cnt['free_only'] += any_two


def toys():
    rng = Random(151003)
    cnt = Counter()
    for j in range(1200):
        blocks = [q for q in range(3) for _ in range(rng.randint(2,4))]
        n = len(blocks)
        p = rng.uniform(.32,.9)
        edges = [(x,y) for x,y in combinations(range(n),2)
                 if blocks[x]!=blocks[y] and rng.random()<p]
        g = graph(n,edges)
        bare = graph(n,[(x,y) for x,y in edges if not g[x]&g[y]])
        if j%4<2:
            colouring = {(x,y):blocks[x]==0 for x,y in edges}
        else:
            orientation = [rng.randrange(2) for _ in blocks]
            colouring = {(x,y): (blocks[y]==1+orientation[x] if blocks[x]==0
                                  else bool(rng.randrange(2))) for x,y in edges}
        red,blue = [graph(n,[(x,y) for x,y in edges if bare[x]>>y&1 or
                               colouring[x,y]==colour]) for colour in (True,False)]
        C = safe_rank(g,bare)
        assert simple_tf(red) and simple_tf(blue)
        F = (1<<n)-1
        if j%2:
            F ^= 1<<rng.randrange(n)
        for h,k in [(red,blue),(blue,red)]:
            for v in bits(F):
                if (h[v]&F).bit_count()==3:
                    test(g,h,k,F,C,v,cnt)
    print('Tripartite hosts: 1200. Seed: 151003.')
    print('Degree-three roots, tight, pair tests, marked tests:',
          cnt['degrees'],cnt['tight'],cnt['pairs'],cnt['spokes'])
    print('Failed Q with star alternative, coinciding nonadjacent spoke certificates:',
          cnt['replaced'],cnt['coincide'])
    print('Two distinct candidates: named, with stars, with coincidence, free-only:',
          cnt['named'],cnt['stars'],cnt['plus'],cnt['free_only'])
    assert cnt['coincide'] and cnt['replaced'] and cnt['stars']>cnt['named']


def family():
    for r in (1,3,4,6):
        for g,sides in verify(r):
            for h,k in (sides,sides[::-1]):
                t = ((1<<len(g))-1) & ~(1|h[0])
                stars = [star(g,h,k,0,w,t) for w in bits(h[0])]
                assert len(stars)==3 and min(map(len,stars))>=2
                if r==1:
                    A,B = sorted(stars[0])[:2]
                    repair(h,t,A,B,7+int(len(g)>13)*3)
    print('Both versions of each example: all six spokes admit multiple replacements.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    toys()
    family()
