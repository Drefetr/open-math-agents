"""Labelled controls for the path and degree-two fold. No graph data or solvers."""
from itertools import combinations
from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(base), str(base/'Traces')]
from glue import alpha, edge, graph, simple_tf, vertices
from live import induced, match_glue

K2 = graph(2, [(0,1)])


def labelled(n):
    pairs = list(combinations(range(n),2))
    for m in range(1 << len(pairs)):
        h = graph(n, [pairs[i] for i in vertices(m)])
        if simple_tf(h):
            yield h


def fold(h, v):
    x,y = vertices(h[v])
    assert not h[x] & (1 << y)
    rest = ((1 << len(h))-1) ^ (h[v] | (1 << v))
    g = list(induced(h, rest)) + [0]
    for i,u in enumerate(vertices(rest)):
        if (h[x] | h[y]) >> u & 1:
            edge(g, i, len(g)-1)
    return tuple(g)


def pentagon(h,v):
    x,y = vertices(h[v])
    return any(h[p] & h[y] & ~(1 << v) for p in vertices(h[x] & ~(1 << v)))


def suppress(h,x,a,b,y):
    ids = [i for i in range(len(h)) if i not in (a,b)]
    out = list(induced(h, sum(1<<i for i in ids)))
    edge(out,ids.index(x),ids.index(y))
    return tuple(out)


def check():
    totals = [0]*9
    print('n TF folds eligible through-C5 paths eligible old-xy oriented-eligible gains')
    for n in range(3,7):
        c = [0]*len(totals)
        for h in labelled(n):
            c[0] += 1
            cap = alpha(h)
            twos = [i for i,row in enumerate(h) if row.bit_count()==2]
            for v in twos:
                c[1] += 1
                r = fold(h,v)
                assert len(r)==n-2 and alpha(r)==cap-1
                assert simple_tf(r) == (not pentagon(h,v))
                if simple_tf(r):
                    c[2] += 1
                    out = match_glue(r,K2)
                    assert len(out)==n+1 and alpha(out)==cap
                    c[8] += 1
                else:
                    c[3] += 1
            for a,b in combinations(twos,2):
                if not h[a] >> b & 1:
                    continue
                x, = vertices(h[a] ^ (1 << b))
                y, = vertices(h[b] ^ (1 << a))
                assert len({x,a,b,y}) == 4
                c[4] += 1
                r = suppress(h,x,a,b,y)
                assert len(r)==n-2 and alpha(r)==cap-1
                legal = not (h[x] & h[y] & ~((1<<a)|(1<<b)))
                assert simple_tf(r)==legal==(not pentagon(h,a))==(not pentagon(h,b))
                if legal:
                    c[5] += 1
                    c[6] += h[x] >> y & 1
                    c[7] += 2
                    out = match_glue(r,K2)
                    assert len(out)==n+1 and alpha(out)==cap
                    c[8] += 1
        print(n,*c)
        totals = [x+y for x,y in zip(totals,c)]
    print('all',*totals)
    assert totals == [6225,15621,13041,2580,7824,6144,3072,12288,19185]
    print('Unoriented all-endpoint eligible paths:',totals[5])
    print('Oriented induced eligible paths:',2*(totals[5]-totals[6]))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
