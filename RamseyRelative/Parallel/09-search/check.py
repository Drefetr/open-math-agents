"""Independent tiny enumeration, negative controls, host and edit replays."""
from itertools import combinations, product
import json
from pathlib import Path
import sys

import decide
from compact import compact
from family import base, PROTECT
from host import adjacency, bits, free, pack, read_host, require, safe_sets, safe_witness
import slots


def raw_free(vertices, edges):
    return not any(i in vertices and j in vertices for i, j in edges)


def subsets(n):
    return [set(c) for k in range(n+1) for c in combinations(range(n), k)]


def brute(C, raw, A, D):
    """Literal row product and maximum independent-set size, no bit solver."""
    e = [(0, 1), (1, 2), (0, 4), (2, 4), (1, 6), (3, 4), (4, 5), (5, 6), (3, 6)]
    sites = [S for S in subsets(7) if raw_free(S, e)]
    for Y, U, V, W, T in product(raw, repeat=5):
        rows = (A, Y, D, U, V, W, T)
        if any(rows[i] & rows[j] for i, j in e):
            continue
        if all(len(S) + max(len(I) for I in raw if all(I.isdisjoint(rows[i]) for i in S))
               <= C for S in sites):
            return True
    return False


def tiny():
    totals = [0, 0]
    outside = 0
    for n in range(4):
        labels = range(n)
        pairs = list(combinations(labels, 2))
        for mask in range(1 << len(pairs)):
            E = [pairs[i] for i in bits(mask)]
            if len(E) == 3:
                continue
            g, P = adjacency(n, E), (1 << n)-1
            raw = [X for X in subsets(n) if raw_free(X, E)]
            C = 4
            ranks = decide.deck(g, P, C)
            for k in range(-1, n+2):
                require(sorted(decide.independent(g, P, k)) ==
                        sorted(pack(X) for X in raw if len(X) == k), 'rank enumeration')
            for a, d in product(raw, repeat=2):
                A, D = pack(a), pack(d)
                for mode in range(3):
                    res = decide.solve(g, P, C, ranks, A, D, mode)
                    yes = decide.replay(g, P, C, A, D, res, mode)
                    if mode:
                        opts = [I for I in raw if not I & (a | d)]
                        expected = any(all(set.union(*q) & I for I in raw if len(I) == C-1)
                                       for q in product(opts, repeat=mode))
                        outside += 1
                    else:
                        expected = brute(C, raw, a, d)
                        totals[int(yes)] += 1
                    require(yes == expected, 'brute comparison')
    print('Tiny seven-row no/yes, outside comparisons', *totals, outside)

    # Exhaustively compare the safe generator with the definition even
    # for graphs outside the host class, including K4.
    pairs = list(combinations(range(5), 2))
    for m in range(1024):
        E = {pairs[i] for i in bits(m)}
        tri = [t for t in combinations(range(5), 3) if set(combinations(t, 2)) <= E]
        bare = E - {e for t in tri for e in combinations(t, 2)}
        actual = sorted(x for k in range(6) for x in safe_sets(adjacency(5, bare), tri, 31, k))
        expected = sorted(pack(X) for X in subsets(5)
                          if raw_free(X, bare) and not any(set(t) <= X for t in tri))
        require(expected == actual, 'safe generator')
    print('All 1024 labelled graphs on five points passed the safe-set comparison')


def selector():
    """An abstract lower-rank obstruction without an ambient host."""
    def leaves(tree):
        return [tree] if len(tree) == 2 else leaves(tree[2])+leaves(tree[3])

    for m in (3, 4, 5):
        n, C = 4+2*m, m+3
        L, S = [0, 1], range(2, m+2)
        H, R = range(m+2, n-2), [n-2, n-1]
        g = adjacency(n, list(product(L, S))+list(product(S, H))+list(product(H, R)))
        P = (1 << n)-1
        ranks = decide.deck(g, P, C)
        a, z = pack([0, n-2]), pack([1, n-1])
        for mode in (1, 2):
            res = decide.solve(g, P, C, ranks, a, z, mode)
            require(decide.replay(g, P, C, a, z, res, mode) == (mode == 2), 'outside')
        counts = []
        for key, A, Z in decide.edits(a, z):
            res = decide.solve(g, P, C, ranks, A, Z)
            require(not decide.replay(g, P, C, A, Z, res), 'abstract repair')
            ls = leaves(res['refutation'])
            require(any(t.bit_count() == m for _, t in ls) or key != 'keep', 'lower')
            counts.append(len(ls))
        print('Abstract selector m, proof leaves (keep then erasures)', m, counts)


def blockage():
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'Blockage'))
    import search as b
    red = b.selected(6, b.LINK) | b.selected(3, b.SPOKES)
    return dict(n=22, cap=7, terminal=list(range(22)), root=b.v,
                edges=[list(e) for e in sorted(b.HOST)],
                sign=[[x, y, int((x, y) not in red)] for x, y in b.LINK + b.SPOKES])


def rejects(fn):
    try:
        fn()
    except (ValueError, KeyError):
        return
    raise AssertionError('accepted a bad input or proof')


def diagnostics():
    def small():
        # Mark terminal edge 6-7 through label 8 only. It needs exactly
        # one sign, even though no terminal triangle contains it.
        return dict(n=9, root=0, terminal=list(range(8)), cap=8,
                    edges=[[0, 1]] + compact()['edges'][1:5] +
                    [[i, j] for i in [2, 3] for j in [4, 5]] +
                    [[6, 7], [6, 8], [7, 8]],
                    sign=[x for x in compact()['sign'] if x[1] < 6]+[[6, 7, 1]])
    h = read_host(small())
    require(h['sides'][1][0][6] == 128 and not h['sides'][0][0][6], 'external marking')
    # Explicitly compare an out-of-range cap on a nonempty P.
    result = decide.run(small())
    require(all('rows' in x for x in result.values()), 'vacuous ranks')
    rejects(lambda: decide.run(small(), dict(list(result.items())[1:])))
    reject = []
    bad = small()
    bad['sign'].pop()
    reject.append(bad)
    bad = small()
    bad['edges'].append([2, 3])
    reject.append(bad)
    bad = small()
    bad['edges'].append([0, 6])
    reject.append(bad)
    bad = small()
    bad['sign'] = [[i, j, 0] for i, j, s in bad['sign']]
    reject.append(bad)
    bad = small()
    bad['sign'] = [[i, j, 1 if i > 1 else s] for i, j, s in bad['sign']]
    reject.append(bad)
    bad = small()
    bad['cap'] = 4
    reject.append(bad)
    for bad in reject:
        rejects(lambda: read_host(bad))
    g = adjacency(3, [])
    rejects(lambda: decide.replay(g, 7, 4, 7, 7, {'refutation': [18, 3]}))
    rejects(lambda: decide.replay(g, 7, 4, 0, 0, {'refutation': [18, 7]}))
    rejects(lambda: decide.replay(g, 7, 4, 0, 0, {'rows': [0]*7}))
    print('Nonterminal marking, empty ranks, coverage, six host rejections and three bad proofs checked')


def full(name, data, predicted=None):
    h = read_host(data)
    out = decide.run(data)
    decide.run(data, json.loads(json.dumps(out)))
    print(name, 'n, N, C, bare, marked, triangles',
          *(h[k] for k in ('n', 'N', 'cap', 'bare', 'marked', 'triangles')))
    for s, (g, shores) in enumerate(h['sides']):
        C = h['cap']
        ranks = decide.deck(g, h['P'], C)
        print(' sign', s, 'top near lower', *(len(ranks[k]) for k in (C-1, C-2, C-3)))
        for d, (a, z) in enumerate(shores):
            def ok(k):
                return 'rows' in out[f'{s}/{d}/{k}']
            e = list(decide.edits(a, z))[1:]
            count = sum(ok(k) for k, _, _ in e)
            print(' shore', d, 'ind bip keep', *(int(ok(k)) for k in ('ind', 'bip', 'keep')),
                  'one-edit yes/total', count, len(e))
            if name in ('edge', 'bridge'):
                K, T = map(pack, PROTECT[s])
                for _, A, D in decide.edits(a, z):
                    rows = [A, 1 << 60, D, K, 1 << 61, K, T]
                    decide.replay(g, h['P'], C, A, D, {'rows': rows})
    if predicted is not None:
        target = {k: v for k, v in out.items() if k.split('/')[-1] not in ('ind', 'bip')}
        require(set(predicted) == set(target), 'missing predictions')
        for key, rows in predicted.items():
            require((rows is not None) == ('rows' in target[key]), 'classification')
            if rows is not None:
                s, d, edit = key.split('/')
                g, shores = h['sides'][int(s)]
                _, A, D = next(x for x in decide.edits(*shores[int(d)]) if x[0] == edit)
                decide.replay(g, h['P'], h['cap'], A, D, {'rows': rows})
        print(' all', len(predicted), 'predictions confirmed')


if __name__ == '__main__':
    tiny()
    diagnostics()
    selector()
    full('Blockage', blockage())
    full('base', base())
    full('edge', compact())
    full('bridge', compact(True))
    cert = slots.check_core()
    for n, nonedges in [(4, [(0, 2), (1, 3)]),
                        (5, [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)])]:
        full(f'cycle{n}', slots.build(n, nonedges), dict(slots.classify(n, nonedges, cert)))
