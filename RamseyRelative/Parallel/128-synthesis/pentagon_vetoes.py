"""Check the symbolic implications and a private-pair installation."""
from itertools import product
from shared_relay_loss import edge, induced, install, forbidden, subsets, safe


def implications(extra):
    F = set('izjed')
    pairs = ['ij', 'iz', 'jz', 'id', 'je'] + (['de'] if extra else [])
    masks = [S for S in subsets(F) if ('d' not in S or 'i' in S)
             and ('e' not in S or 'j' in S) and (not S or S & set('ij'))]
    feasible = []
    for A, B in product(masks, repeat=2):
        if any((u not in A and v not in B) or (v not in A and u not in B)
               for u, v in pairs):
            continue
        feasible.append((A, B))
        assert set('ij') <= A or set('ij') <= B
        if 'j' not in A:
            assert set('ijze') <= B and (not extra or B == F)
        if 'i' not in A:
            assert set('ijzd') <= B and (not extra or B == F)
        if not A:
            assert B == F
    assert feasible
    # Formal masks only. No assertion of graph realizability.
    assert any('j' not in A and B != F for A, B in feasible) == (not extra)
    return len(feasible)


def rank(G):
    blocks = forbidden(G)
    return max(len(S) for S in subsets(G) if safe(blocks, S))


def private_pairs():
    G = {}
    cycle = 'izjed'
    for i, v in enumerate(cycle):
        edge(G, v, cycle[i-1])
    for k in range(5):
        edge(G, str(k)+'0', str(k)+'1')
    for b in range(2):
        for k in (1, 2):
            edge(G, '0'+str(b), str(k)+str(1-b))
    for v, row in zip(cycle, ('01', '31 41', '00', '20 40', '11 30')):
        for x in row.split():
            edge(G, v, x)
    R = induced(G, set(cycle))
    assert rank(G) == 6 and rank(R) == 5
    X = G['i'] & set(R)
    assert X == {'01'}
    W = induced(R, X)
    rows = [G[v] & set(W) for v in 'je']
    assert not rows[0] & rows[1]
    out = install(W, rows)
    edge(out, 'site0', 'site1')
    assert len(out) == len(R)+1 and rank(out) == 5
    return len(out), rank(out)


if __name__ == '__main__':
    print('formal masks without/with de', implications(False), implications(True))
    print('private pairs output order, rank', private_pairs())
