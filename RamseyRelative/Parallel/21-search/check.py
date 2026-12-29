"""Replay the entire fixture suite and the special witnesses of the theorem."""
from collections import Counter, defaultdict
from itertools import combinations, product

from host import adjacency, bits, pack, read_host, require, safe_sets
from pairs import build
from verify import (CUT, DIRECT, catalogue, check, check_rows, connected, load,
                    masks, misses, ranks, replay)


def reject(fn, reason):
    try:
        fn()
    except ValueError as exc:
        require(str(exc).startswith(reason), f'unexpected rejection {exc}')
        print(' rejected', reason)
        return
    raise ValueError('accepted mutation')


def diagnostics():
    # Cross-check ambient enumeration against the definition on every graph
    # on five labelled vertices, without assuming K4-freeness.
    pairs = list(combinations(range(5), 2))
    for m in range(1024):
        edges = {pairs[i] for i in bits(m)}
        triangles = [t for t in combinations(range(5), 3) if set(combinations(t, 2)) <= edges]
        bare = edges - {e for t in triangles for e in combinations(t, 2)}
        expected = {u for u in range(32) if all(u & pack(e) != pack(e) for e in bare)
                    and all(u & pack(t) != pack(t) for t in triangles)}
        got = [t for k in range(6) for t in safe_sets(adjacency(5, bare), triangles, 31, k)]
        require(sorted(got) == sorted(expected), 'ambient enumeration')
    print('ambient graphs checked 1024')
    # 6-7 is marked only through nonterminal 8.
    d = dict(n=9, cap=8, root=0, terminal=list(range(8)),
             edges=[[0, i] for i in range(1, 6)] +
                   [[i, j] for i in (2, 3) for j in (4, 5)] + [[6, 7], [6, 8], [7, 8]],
             sign=[[0, i, int(i > 3)] for i in range(2, 6)] +
                  [[i, j, (i+j) % 2] for i in (2, 3) for j in (4, 5)] + [[6, 7, 1]])
    h = read_host(d)
    require(h['external'] == 1 and [g[6] for g, _, _ in h['sides']] == [0, 128],
            'external marking')
    print('marked only through deleted label', h['external'])
    reject(lambda: read_host(dict(d, sign=d['sign'][:-1])),
           'sign precisely the ambient marked edges in F')
    reject(lambda: read_host(dict(d, edges=d['edges'][:-1])),
           'sign precisely the ambient marked edges in F')
    reject(lambda: read_host(dict(d, cap=4)), 'ambient safe set exceeds cap')
    print('mask counts direct cut classes', *(len(masks(e)) for e in [DIRECT, CUT]+catalogue()))


def family(h, s, deck):
    """Every family claim used at the finite seed, also tested at q=2."""
    g, shores, H = h['sides'][s]
    P, C = h['P'], h['cap']
    q = C-50
    require(h['N'] == h['n'] == 160+2*q and h['p'] == 1 and
            h['shores'] == [(2, 3), (4, 5)], 'seed labels')
    require(connected(g, P) and H[1] & P == 1 << 60, 'connectivity or p')
    endpoints = pack([157, 158])
    require(g[157] & endpoints and all(t & endpoints for t in deck[C-1]), 'top hit')
    # No independent transversal outside either shore. The proof files
    # check this at every tested q. The seed also has singleton projections.
    if not q:
        for a, z in shores:
            projected = {t & ~(a | z) for t in deck[C-1]}
            require({1 << 157, 1 << 158} <= projected, 'singleton forces')
    if s:
        return
    z, x = shores[0]
    require(z == pack([6, 7, 8, 9, 26, 27, 28, 29, 30, 32, 34, 41]+list(range(60, 87))),
            'z row')
    groups = [pack([158, *range(87, 95)]), pack([157, *range(95, 103)])]
    require(all(g[i] & groups[1] == groups[1] for i in bits(groups[0])), 'cross edges')
    fixed = {0: x, 2: z, 1: 0, 6: 0}
    demands = ranks(C, CUT)
    tests = 0
    for j, side in enumerate(groups):
        for choices in product((0, 1), repeat=q):
            projection = pack(160+2*i+v for i, v in enumerate(choices))
            target = z | side | projection
            require(target in deck[C-2] and not x & target, 'near obstruction')
            other = pack(160+2*i+1-v for i, v in enumerate(choices))
            rows = [x, 0, z, pack([6, 51]), pack([11, 53, 157+j]) | other, pack([6, 28]), 0]
            check_rows(rows, g, P, 7, CUT, fixed)
            require(list(misses(rows, demands, deck)) == [(81, target)], 'single miss')
            tests += 1
    # A solution of the five-row test with just one T contact.
    rows = [x, 0, z, pack([6, 51]), pack([11, 53, 157]), pack([6, 28]), 1 << 60]
    replay({'rows': rows}, g, P, P, 7, CUT, {0: x, 2: z}, demands, deck)
    print('  individually necessary xvt clauses', tests, 'Y empty and T=E passed')
    if not q:
        # A real trace, wrong proof. Dropping the splits leaves attainable hits.
        reject(lambda: replay({'no': [81, z | groups[0]]}, g, P, P, 7, CUT,
                              fixed, demands, deck), 'leaf still has a hit')
        reject(lambda: replay({'rows': rows[:-1]+[0]}, g, P, P, 7, CUT,
                              fixed, demands, deck), 'uncovered trace')


def run():
    diagnostics()
    totals = defaultdict(Counter)
    accepted = defaultdict(Counter)
    host_count = accepted_count = solved_count = 0
    for name in ('edge', 'cycle5', 'overlap', 'pair', 'pair2'):
        print(name)
        layer = name.startswith('pair')
        data = build(2) if name == 'pair2' else load(f'inputs/{name}.json')
        proof = load(f'proofs/{name}.json')
        verdicts = check(data, proof, name in ('edge', 'cycle5'), family if layer else None)
        inside = all(verdicts[f'{s}/{d}/bip'] == '+' and verdicts[f'{s}/{d}/ind'] == '-'
                     for s in range(2) for d in range(2))
        require(inside == (name != 'cycle5'), 'premise classification')
        host_count += 1
        accepted_count += inside
        solved_count += '?' not in verdicts.values()
        for key, verdict in verdicts.items():
            mode = key.split('/')[-1]
            if '-' in mode:
                mode = 'erase'
            totals[mode][verdict] += 1
            if inside:
                accepted[mode][verdict] += 1
        expected = {'0/0/1/empty'} if layer else set()
        require({key for key, v in verdicts.items() if v == '-' and key.endswith('empty')}
                == expected, 'empty-row failures')
    print('hosts generated accepted solved unknown', host_count, accepted_count,
          solved_count, host_count-solved_count)
    print('mode     all yes/no/?      accepted yes/no/?')
    for mode in sorted(totals):
        def counts(table):
            return ' '.join(f'{table[mode][v]:4d}' for v in '+-?')
        print(f'{mode:8s}', counts(totals), '  ', counts(accepted))
    require(not any(c['?'] for c in totals.values()), 'incomplete run')


if __name__ == '__main__':
    run()
