"""All labelled one-root K4-free hosts on five vertices and both terminal signs."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from glue import graph, simple_tf, vertices
from joint import subsets, profile
from blocker import independent


def check():
    n = 5
    root = n-1
    F = (1 << root)-1
    edges = list(combinations(range(n),2))
    hosts = signs = strict = virtual = 0
    for mask in range(1 << len(edges)):
        es = [edges[i] for i in vertices(mask)]
        g = graph(n,es)
        if any(not independent(g,g[u] & g[v]) for u,v in es):
            continue
        hosts += 1
        bare = graph(n, ((u,v) for u,v in es if not g[u] & g[v]))
        U = bare[root]
        W = g[root] ^ U
        P = F ^ U
        safe = [s for s in range(1<<n) if independent(bare,s)
                and all(independent(g,g[u]&s) for u in vertices(s))]
        C = max(s.bit_count() for s in safe)
        M = [(u,v) for u,v in es if v<root and g[u]&g[v]]
        link = [(u,v) for u,v in M if W >> u & W >> v & 1]
        for bits in range(1 << len(M)):
            a = graph(root, [M[i] for i in vertices(bits)])
            b = graph(root, [M[i] for i in vertices(bits ^ ((1<<len(M))-1))])
            if not simple_tf(a) or not simple_tf(b):
                continue
            signs += 1
            old = tuple((bare[i]&F)|a[i] for i in range(root))
            dirty = graph(root, [(u,v) for u,v in link
                                 if b[u] >> v & 1 and old[u] & old[v] & P])
            k = tuple(old[i] | (g[i]&W&~dirty[i] if W >> i & 1 else 0)
                      for i in range(root))
            assert simple_tf(k)
            keep = profile(dirty)(W)
            strict += int(keep>profile(g)(W))
            sets = [s for s in subsets(P) if independent(k,s)]
            assert all(s.bit_count() <= C for s in sets)
            assert all(s.bit_count()<C for s in sets if independent(dirty,s&W))
            for A in subsets(W):
                if not independent(k,A):
                    continue
                cover = independent(dirty,W^A)
                hits = all(A&s for s in sets if s.bit_count()==C)
                assert not cover or hits
                virtual += int(hits and not cover)
    print('Five-vertex hosts, signed directions, strict term gains, trace-only choices:',
          hosts,signs,strict,virtual)
    assert strict and virtual


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
