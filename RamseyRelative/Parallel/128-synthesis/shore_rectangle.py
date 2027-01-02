"""Two-shore rectangle tests. No search over Ramsey orders."""
from shared_relay_loss import edge, forbidden, safe, subsets, induced, bare_rank


def build(p):
    G = {}
    X, Y = [{s+str(i) for i in range(p)} for s in 'xy']
    for x in X:
        for y in Y:
            edge(G, x, y)
    edge(G, 'u', 'w')
    edge(G, 'v', 'w')
    for s in 'xy':
        for j in range(1, p):
            t = 's'+s+str(j)
            edge(G, t+'0', t+'1')
            for i in range(p):
                edge(G, s+str(i), t+str(int(i != j)))
    edge(G, 's0', 's1')
    for a in X | Y:
        edge(G, a, 's1' if a in X else 's0')
    for v in list(G):
        if v.startswith('s'):
            edge(G, v, 'u' if v.endswith('0') else 'v')
    return G, X, Y


def open_rectangle(G, X, Y, H):
    out = induced(G, set())
    out['new'] = set()
    for a in H:
        edge(out, 'new', a)
    for x in H & X:
        for y in H & Y:
            out[x].remove(y)
            out[y].remove(x)
    return out


def check(p):
    G, X, Y = build(p)
    c = 2*p+1
    assert len(G) == 6*p+1 and bare_rank(G) == c
    H = X | Y
    out = open_rectangle(G, X, Y, H)
    assert bare_rank(out) == c+1
    excess = H | {'u', 'v'}
    assert safe(forbidden(out), excess)
    # Every excess must contain each of these vertices.
    for v in excess:
        assert bare_rank(induced(out, {v})) == c
    for v in H:
        assert bare_rank(induced(G, H-{v})) == c
    assert not out['x0'] & out['u'] and 'u' not in out['x0']
    edge(out, 'x0', 'u')
    assert bare_rank(out) == c
    if p == 2:
        F = forbidden(G)
        traces = []
        for T in subsets(set(G)-H):
            if safe(F, T):
                A, B = [{v for v in U if safe(F, T | {v})} for U in (X, Y)]
                traces.append((c-len(T), A, B))
        for S in subsets(H):
            price = max(max(len(A), len(B), len((A | B) & S),
                            1+max(len(A-S), len(B-S)))-r
                        for r, A, B in traces)
            assert bare_rank(open_rectangle(G, X, Y, S)) == c+price
    return p, c, c-2


if __name__ == '__main__':
    print('width, rank, first deficit', [check(p) for p in (2, 3, 4)])
