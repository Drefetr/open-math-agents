"""Construct a longest fold plan on a triangle-free alpha-critical graph.

Input H is a sequence of bit-mask neighbourhoods on 0,...,len(H)-1.
longest(H) checks the hypotheses, returns original centres in a valid
order and the final graph, and replays the folds. For large applications
the alpha-criticality check can be skipped if proved separately.
This is an exact, potentially exponential search. No optimiser is used.
"""
from collections import deque
from functools import lru_cache
from fold import alpha, fold, graph, induced, labelled, simple_tf, vertices
from chains import critical, depths, edges_split, two


def representatives(h):
    """One maximum independent set in each path or cycle on V_2."""
    rest = two(h)
    out = 0
    while rest:
        v = next((i for i in vertices(rest) if (h[i]&rest).bit_count()<=1),
                 next(vertices(rest)))
        out |= 1<<v
        rest &= ~((1<<v)|h[v])
    # Whenever no endpoint remains, any vertex in a cycle is suitable.
    return out


def violation(h, selected):
    """Return selected vertices on a short odd closed walk, or zero.

    On the parity double cover use length 1 - s_i - s_j on edge ij.
    All weights are zero or one since the centres are independent.
    """
    n = len(h)
    for root in range(n):
        dist = [4]*(2*n)
        parent = [-1]*(2*n)
        dist[root] = 0
        todo = deque([root])
        while todo:
            state = todo.popleft()
            i = state%n
            for j in vertices(h[i]):
                cost = 1-int(bool(selected & ((1<<i)|(1<<j))))
                k = j + (n if state<n else 0)
                new = dist[state]+cost
                if new < dist[k]:
                    parent[k],dist[k] = state,new
                    if k==root+n:
                        path = 0
                        while k!=-1:
                            path |= 1<<(k%n)
                            k=parent[k]
                        assert path & selected
                        return path & selected
                    (todo.append if cost else todo.appendleft)(k)
    return 0


def longest(h, *, assume_critical=False):
    h = tuple(h)
    if any(row<0 or row >> len(h) or any(not (h[j]>>i&1) for j in vertices(row))
           for i,row in enumerate(h)) or not simple_tf(h):
        raise ValueError('Expected a simple undirected triangle-free graph')
    if not assume_critical and not critical(h):
        raise ValueError('Exact dynamic normalisation requires an alpha-critical input')

    @lru_cache(None)
    def solve(s):
        bad = violation(h,s)
        if not bad:
            return s
        best = 0
        for i in vertices(bad):
            result = solve(s ^ (1<<i))
            if result.bit_count()>best.bit_count():
                best=result
            if best.bit_count()+1==s.bit_count():
                break
        return best

    chosen = list(vertices(solve(representatives(h))))
    labels = list(range(len(h)))
    out = h
    for v in chosen:
        i = labels.index(v)
        labels = [z for j,z in enumerate(labels) if j!=i and not (out[i]>>j&1)]+[None]
        out = fold(out,i)
        assert simple_tf(out)
    return chosen,out


def check():
    small = 0
    for n in range(1,7):
        for h in labelled(n):
            if critical(h):
                plan,g = longest(h)
                assert len(plan)==max(depths(h))
                assert alpha(g)+len(plan)==alpha(h)
                small+=1
    print('Critical inputs with optimal replay through order six:',small)
    h = edges_split([(0,1),(0,2),(1,2),(2,3)])
    plan,g = longest(h)
    assert len(plan)==2 and len(g)==8
    print('Order-twelve optimal original centres:',plan)
    for n in (5,7,9,11,13,21,41):
        h=graph(n,[(i,(i+1)%n) for i in range(n)])
        plan,g = longest(h,assume_critical=True)  # odd cycles are critical
        assert len(plan)==(n-5)//2 and len(g)==5
    print('Odd-cycle plans through the 41-cycle control: pass')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
