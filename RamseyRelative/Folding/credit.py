"""Exact finite checks for Credit.md and the mixed-cost formula of Chains.md."""
from functools import lru_cache
from itertools import combinations
from fold import alpha, fold, graph, induced, labelled, simple_tf, vertices, match_glue, K2
from chains import critical, cycles, two, edges_split, independent
from joint import subsets
from blocker import neighbours


def keep(h, selected):
    return induced(h, selected)


@lru_cache(None)
def block(t):
    if not t:
        return ()
    if t==1:
        return K2
    return match_glue(block(t//2),block(t-t//2))


def remap(mask, rest):
    return sum(1 << i for i,v in enumerate(vertices(rest)) if mask >> v & 1)


@lru_cache(None)
def mixed(h, selected):
    if not selected:
        return 0
    best = len(h)+1
    full = (1<<len(h))-1
    for v in vertices(selected):
        bit = 1<<v
        rest = full & ~(bit|h[v])
        nxt = remap(selected^bit,rest)
        assert nxt.bit_count()==selected.bit_count()-1
        best = min(best, 1+h[v].bit_count()+mixed(keep(h,rest),nxt))
        if h[v].bit_count()==2:
            r = fold(h,v)
            if simple_tf(r):
                best = min(best, 2+mixed(r,nxt))
    return best


def forest_cost(h, selected):
    # A component consists of centre labels and the union of their endpoint sets.
    parts = []
    for i in vertices(selected):
        joined = (1<<i)|h[i]
        for p in list(parts):
            if joined & p:
                joined |= p
                parts.remove(p)
        parts.append(joined)
    cs = [c for c in cycles(h) if c.bit_count()%2]
    for k in range(len(parts)+1):
        for removed in combinations(parts,k):
            if all(c & sum(removed) or c.bit_count()-2*(c&selected).bit_count() >= 5
                   for c in cs):
                return 2*selected.bit_count()+k
    raise AssertionError


def check():
    for t in range(1,6):
        g=block(t)
        assert simple_tf(g) and alpha(g)==t
        assert len(g)==2*t+sum(j.bit_count() for j in range(t))
    thirteen=graph(13,[(i,(i+j)%13) for i in range(13) for j in [1,5]])
    assert simple_tf(thirteen) and alpha(thirteen)==4
    print('Balanced orders:', [len(block(t)) for t in range(1,6)],'cap-four circulant: pass')
    ranks = plans = critical_folds = 0
    for n in range(1,7):
        for h in labelled(n):
            a = alpha(h)
            full = (1<<n)-1
            for S in subsets(full):
                if not S or not independent(h,S):
                    continue
                t = S.bit_count()
                E = sum(h[i].bit_count()-2 for i in vertices(S))
                overlap = sum(max(0,(S & row).bit_count()-1) for row in h)
                erased = S | neighbours(h,S)
                assert erased.bit_count() == 3*t+E-overlap
                assert alpha(keep(h,full^erased))<=a-t
                ranks+=1
            if not critical(h):
                continue
            for v in vertices(two(h)):
                x,y = vertices(h[v])
                assert (h[x]&h[y]) == (1<<v)
                assert critical(fold(h,v))  # includes folds making triangles
                critical_folds += 1
            for S in subsets(two(h)):
                if S and independent(h,S):
                    assert mixed(h,S)==forest_cost(h,S)
                    plans+=1
    print('Independent screens, critical folds, mixed plans:',ranks,critical_folds,plans)
    h=edges_split([(0,1),(0,2),(1,2)])
    S=(1<<4)|(1<<7)
    assert mixed(h,S)==forest_cost(h,S)==5
    count=0
    for h in [h,edges_split([(0,1),(0,2),(1,2),(2,3)])]+[
            graph(k,[(i,(i+1)%k) for i in range(k)]) for k in [5,7,9,11,13]]:
        for S in subsets(two(h)):
            if S and independent(h,S):
                assert mixed(h,S)==forest_cost(h,S)
                count+=1
    print('Additional mixed plans:',count)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
