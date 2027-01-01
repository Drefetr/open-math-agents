"""Finite checks for PacketConversion. Standard library only."""
from collections import Counter
from itertools import combinations_with_replacement, product
from record_splits import conflicts, e, pairs, rank, safe, subsets

stats = Counter()


def check_decoder():
    # State = quota, selected positions, old presence of label.
    states = [(h, a, old) for h in range(1, 5)
              for a in subsets(range(h+1)) if 0 < len(a) <= h
              for old in (0, 1)]
    for width in (1, 2, 3):
        for batch, miss, c in product(combinations_with_replacement(
                states if width < 3 else states[:26], width), (0, 1), (0, 3)):
            left = miss*(c+min(min(a) for h, a, old in batch))
            right = sum(h-max(a) for h, a, old in batch if not old)
            restored = miss+sum(1-old for h, a, old in batch)
            assert left+right-restored <= c+sum(h-len(a) for h, a, old in batch)
            stats['decoder cases'] += 1


def marked():
    # Two pivots with one differing bit, common guard and pendant mates.
    # A diamond attached at the guard gives an exact same-order test.
    o, x, a, b, g, d, p, q, t = range(9)
    v = frozenset(range(13))
    edges = {e(o, a), e(x, b), e(a, b), e(g, o), e(g, x), e(g, d)}
    edges |= {e(i, j) for i, j in zip((o, x, g, d), range(9, 13))}
    edges |= set(pairs((p, q, d))) | set(pairs((p, q, t)))
    old = conflicts(v, edges)
    c0 = rank(v, old)
    assert max(len(s) for s in subsets(v) if {o, x} <= s and safe(s, old)) == c0-1
    rest = v-{d}
    kept = {ij for ij in edges if ij <= rest}
    assert rank(rest, conflicts(rest, kept)) == c0
    row = {g, a, 9, 10}
    assert not any(ij <= row for ij in kept)
    output = kept | {e(13, i) for i in row}
    new = conflicts(rest | {13}, output)
    assert rank(rest | {13}, new) == c0
    assert len(edges-old) == 5 and len(output-new) == 3
    stats['strict same-order drops'] += 1


def control(m, r, dense):
    # Pivots, bits, common guards, dummy endpoints and their leaves.
    edges, adj = set(), {}

    def edge(a, b):
        edges.add(e(a, b))
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)

    def neighbours(t):
        return frozenset().union(*(adj[p] for p in t))

    leaf = lambda x: ('leaf', x)
    labels = [('x', i) for i in range(m)]
    guards = [('g', i) for i in range((r+2)*m)]
    bits = [[(('u', i, j), ('v', i, j)) for j in range(r)] for i in range(m)]
    extra = [[(('A', i, j), ('B', i, j)) for j in range(4*r)] for i in range(m)]
    dummy = [v for block in extra for ab in block for v in ab]
    for x in labels+guards+dummy:
        edge(x, leaf(x))
    for x in labels:
        for g in guards:
            edge(x, g)
    for i in range(m):
        for u, v in bits[i]+(extra[i] if dense else []):
            edge(u, v)
            for j, x in enumerate(labels):
                edge(x, u if i == j else v)
    cap = len(adj)//2
    assert cap == m+r*m+len(guards)+8*r*m
    assert all(not adj[x] & adj[y] for x, y in edges)
    base = set(guards) | {leaf(x) for x in labels+dummy} | {u for row in bits for u, v in row}
    assert len(base) == cap and not neighbours(base) & base

    # Exact rank given the chosen pivots and sites. On the rest,
    # guards and extra points are dominated by their private leaves.
    # Delete those endpoints, then solve the remaining matching.
    old_vertices = set(adj)
    constants = set(guards+dummy)
    residual = old_vertices-constants-set(labels)
    residual_edges = [f for f in edges if f <= residual]
    assert sum(map(len, residual_edges)) == len(frozenset().union(*residual_edges))
    assert not neighbours(leaf(p) for p in constants)-constants

    def optimum(chosen, deleted):
        assert not neighbours(chosen) & chosen
        allowed = residual-deleted-neighbours(chosen)
        assert all(leaf(p) in allowed for p in constants)
        return len(chosen)+len(allowed)-sum(f <= allowed for f in residual_edges)

    for s in subsets(labels):
        d = 0 if len(s) < 2 else r*len(s)
        assert cap-optimum(s, set()) == d
        assert r*len(s)-d == (r if len(s) == 1 else 0)
        if s:
            assert len(neighbours(s) & base) == len(guards)+(r+1)*len(s)
        stats['old profiles'] += 1

    sites = []
    seed = labels[0]
    deleted = {u for u, v in bits[0]}
    for i, x in enumerate(labels[1:], 1):
        if dense:
            assert sum(a in adj[x] and b in adj[seed] and e(a, b) in edges
                       for a, b in extra[i]) == 4*r
        for j in range(r):
            left = adj[seed]-deleted-{v for u, v in bits[i][:j]}
            right = adj[x]-{u for u, v in bits[i][j:]}
            row = (left | right)-set(dummy)
            assert not neighbours(row) & row and set(guards) <= row
            site = ('site', i, j)
            sites.append(site)
            for t in row:
                edge(site, t)
    assert all(not adj[x] & adj[y] for x, y in edges)
    for d in (deleted, set()):
        assert len(adj)-len(d) == 2*cap+r*(m-1)-len(d)
        best = 0
        for s in subsets(labels+sites):
            best = max(best, optimum(s, d))
            stats['installed rank cases'] += 1
        assert best == cap
        stats['funded outputs'] += 1


if __name__ == '__main__':
    check_decoder()
    marked()
    for m, r in [(3, 3), (4, 3), (3, 4)]:
        for dense in (False, True):
            control(m, r, dense)
    print(dict(stats))
