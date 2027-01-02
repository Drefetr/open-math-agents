"""Local checks of the path gain, rooted closure and arbitrary completion."""
from itertools import combinations
from shared_relay_loss import bare_rank, edge, induced, install, subsets


def path(p):
    P = ['p'+str(i) for i in range(p)]
    G = {}
    for i, j in combinations(range(p), 2):
        a = 'a%d_%d' % (i, j)
        edge(G, P[i], a)
        if j == i+1:
            edge(G, P[j], a)
        else:
            b = 'b%d_%d' % (i, j)
            edge(G, a, b)
            edge(G, P[j], b)
    W = induced(G, set(P))
    c = (p-1)*(p-2)//2 + p-1
    assert bare_rank(W) == bare_rank(G) == c
    for i, j in combinations(range(p), 2):
        row = G[P[i]] | G[P[j]]
        assert (not any(W[v] & row for v in row)) == (j == i+1)
        assert bool(G[P[i]] & G[P[j]]) == (j == i+1)
    rows = [G[x] | G[y] for x, y in zip(P, P[1:])]
    out = install(W, rows + [G[P[0]], G[P[-1]]])
    edge(out, 'site'+str(p-1), 'site'+str(p))
    assert len(out) == len(G)+1 and bare_rank(out) == c
    return p, c


def matching_tree(parents):
    p = len(parents)+1
    W = {i: set() for i in range(p)}
    rows = [{i, j} for i, j in enumerate(parents, 1)]
    # For each set of sites the maximum exterior is the complement of its rows.
    for chosen in subsets(range(p)):
        for root in ({0}, set(W)):
            labels = [root]+rows
            avail = set(W)-set().union(*(labels[i] for i in chosen))
            assert len(avail)+len(chosen) <= p
            if len(avail)+len(chosen) == p:
                if root == {0}:
                    assert all(parents[i-1] in chosen for i in chosen if i)
                else:
                    assert not chosen or 0 in chosen
        if chosen and 0 not in chosen:
            contacts = set().union(*(rows[i-1] for i in chosen))
            assert len(contacts) >= len(chosen)+1
    assert len(set().union(*rows)) == len(rows)+1


if __name__ == '__main__':
    print('labels and preserved cap', [path(p) for p in (3, 4, 5)])
    for tree in ([0, 1, 2, 3], [0, 0, 0, 0], [0, 0, 1, 1, 2, 5]):
        matching_tree(tree)
    print('rooted closure and strict Hall checks passed')
