"""Independent row-proof verifier. Does not import the search program."""
import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path

from host import adjacency, bits, free, pack, read_host, require, safe_sets


def load(path):
    def unique(items):
        obj = dict(items)
        require(len(items) == len(obj), 'duplicate key')
        return obj
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


DIRECT = ((0, 1), (0, 4), (1, 2), (1, 6), (2, 4), (3, 4), (3, 6), (4, 5), (5, 6))
CUT = tuple(e for e in DIRECT if e != (0, 4))


@cache
def masks(edges):
    graph = adjacency(7, edges)
    require(all(free(graph, nbr) for nbr in graph), 'site triangle')
    return tuple(pack(t) for k in range(8) for t in combinations(range(7), k)
                 if not any(i in t and j in t for i, j in edges))


@cache
def catalogue():
    """Add vertices with independent earlier neighbours and no new stable four."""
    graphs = {()}
    for v in range(7):
        children = set()
        for edges in graphs:
            for m in range(1 << v):
                if any((m >> i & 1) and (m >> j & 1) for i, j in edges):
                    continue
                other = [i for i in range(v) if not m >> i & 1]
                if any(not any(i in t and j in t for i, j in edges)
                       for t in combinations(other, 3)):
                    continue
                children.add(tuple(sorted(edges + tuple((i, v) for i in bits(m)))))
        graphs = children
    result, sizes = [], []
    while graphs:
        edges = min(graphs, key=lambda e: (len(e), e))
        orbit = {tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in edges))
                 for p in permutations(range(7))}
        require(orbit <= graphs and max(map(int.bit_count, masks(edges))) == 3, 'orbit')
        result.append(edges)
        sizes.append(len(orbit))
        graphs -= orbit
    require(sizes == [252, 2520, 360, 2520, 2520, 1260, 1260, 2520, 630], 'catalogue')
    return result


def ranks(C, edges):
    return {m: C+1-m.bit_count() for m in masks(edges) if m.bit_count() >= 2}


def misses(rows, demands, deck):
    for mask, rank in demands.items():
        union = 0
        for i in bits(mask):
            union |= rows[i]
        for trace in deck[rank]:
            if not trace & union:
                yield mask, trace


def check_rows(rows, g, scope, size, edges, fixed):
    require(type(rows) is list and len(rows) == size, 'row count')
    for i, row in enumerate(rows):
        require(type(row) is int and row >= 0 and not row & ~scope and free(g, row),
                'illegal membership or row edge')
        require(i not in fixed or row == fixed[i], 'fixed row')
    require(all(not rows[i] & rows[j] for i, j in edges), 'site-edge overlap')


def replay(result, g, domain, scope, size, edges, fixed, demands, deck,
           in_E=None, limit=None):
    require(type(result) is dict, 'verdict')
    if set(result) == {'unknown'} and result['unknown'] is True:
        return '?'
    if set(result) == {'rows'}:
        rows = result['rows']
        check_rows(rows, g, scope, size, edges, fixed)
        if limit is not None:
            require(rows[6].bit_count() <= limit, 'T overflow')
        if in_E is not None:
            require(not rows[6] & ~in_E, 'T outside E')
        require(next(misses(rows, demands, deck), None) is None, 'uncovered trace')
        return '+'
    require(set(result) == {'no'}, 'certificate kind')
    rows = [fixed.get(i, 0) for i in range(size)]
    check_rows(rows, g, scope, size, edges, fixed)
    excluded = [0]*size

    def available(i, v):
        bit = 1 << v
        if i == 6:
            if in_E is not None and not bit & in_E:
                return False
            if limit is not None and rows[6].bit_count() >= limit:
                return False
        return (i not in fixed and scope & bit and not (rows[i] | excluded[i]) & bit
                and not rows[i] & g[v]
                and all(not rows[a+b-i] & bit for a, b in edges if i in (a, b)))

    def tree(node):
        require(type(node) is list and len(node) in (2, 4), 'malformed node')
        i, v = node[:2]
        require(type(i) is int and type(v) is int and min(i, v) >= 0, 'indices')
        if len(node) == 4:
            require(i < size and v < len(g) and available(i, v), 'illegal split')
            rows[i] |= 1 << v
            tree(node[2])
            rows[i] ^= 1 << v
            excluded[i] |= 1 << v
            tree(node[3])
            excluded[i] ^= 1 << v
            return
        mask, trace = i, v
        require(mask in demands and trace.bit_count() == demands[mask]
                and not trace & ~domain and free(g, trace), 'invalid leaf')
        for j in bits(mask):
            require(not rows[j] & trace and not any(available(j, u) for u in bits(trace)),
                    'leaf still has a hit')

    tree(result['no'])
    return '-'


def connected(g, domain):
    reached = domain & -domain
    while True:
        old = reached
        for i in bits(old):
            reached |= g[i] & domain
        if reached == old:
            return reached == domain


REPEAT = ((0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (0, 5), (1, 6), (5, 6))


def check(data, cert, extra=None):
    require(type(cert) is dict and set(cert) == {'format', 'bound', 'tests'}
            and cert['format'] == 'rr33-v1', 'version')
    bound, proofs = cert['bound'], cert['tests']
    require(bound is None or type(bound) is int and bound >= 0, 'bound')
    h = read_host(data)
    C, P = h['cap'], h['P']
    require(type(proofs) is dict, 'proof file')
    print('n N C bare marked triangles marked-only-through-deleted',
          *(h[k] for k in ('n', 'N', 'cap', 'bare', 'marked', 'triangles', 'external')))
    status = {}
    for s, (g, shores, H) in enumerate(h['sides']):
        # Independent enumeration using the ambient include/exclude routine
        # with an empty triangle list. No solver index or cached hits.
        deck = {k: list(safe_sets(g, [], P, k)) for k in (C-1, C-2, C-3)}
        maxima = {C: list(safe_sets(H, [], h['F'], C))}
        E = H[h['p']] & P
        near = deck[C-2]
        mixed = [(i, j, sum(not t & (H[i] | H[j]) for t in near))
                 for i in h['shores'][0] for j in h['shores'][1] if not (H[i] >> j & 1)]
        for i, j, count in mixed:
            require(all(t & (H[i] | H[j] | E) for t in near), 'mixed near missing E')
        print(' sign', s, 'ranks', *map(len, deck.values()), 'old C', len(maxima[C]),
              'connected', connected(g, P), 'E', list(bits(H[h['p']] & P)),
              'overlap', [list(bits(a & z)) for a, z in shores], 'mixed', mixed)

        def ask(key, *args):
            name = f'{s}/{key}'
            require(name in proofs and name not in status, f'coverage {name}')
            status[name] = replay(proofs[name], *args)
            return status[name]

        def repair(key, edges, fixed, in_E=None, limit=None):
            return ask(key, g, P, P, 7, edges, fixed, ranks(C, edges), deck, in_E, limit)

        whole = ask('whole', H, h['F'], h['F'], 1, (), {}, {1: C}, maxima)
        direct = repair('direct', DIRECT, {})
        types = ''.join(repair(f'type{i}', edges, {})
                        for i, edges in enumerate(catalogue(), 1))
        print('  whole direct types', whole, direct, types)
        for d, (a, z) in enumerate(shores):
            outer = ''.join(ask(f'{d}/{key}', g, P, P & ~(a | z), n, (), {},
                                {(1 << n)-1: C-1}, deck) for key, n in [('ind', 1), ('bip', 2)])
            print('  shore', d, 'ind/bip', outer)
            for o, (x, y) in enumerate(((a, z), (z, a))):
                key = f'{d}/{o}/'
                fixed = {0: x, 2: y}
                cells = [
                    repair(key+'empty', CUT, {0: x, 1: 0, 2: y, 6: 0}),
                    repair(key+'zero', CUT, {0: x, 2: y, 6: 0}),
                    repair(key+'one', CUT, fixed, None, 1),
                    repair(key+'E1', CUT, fixed, E, 1),
                    repair(key+'E', CUT, fixed, E),
                    repair(key+'five', CUT, fixed),
                    repair(key+'repeat', REPEAT, {0: x, 1: x, 2: y})]
                if bound is not None:
                    cells += [repair(key+'price', CUT, fixed, None, bound),
                              repair(key+'priceE', CUT, fixed, E, bound)]
                print('   ', f'{s}/{d}/{o}', ''.join(cells))
        if extra:
            extra(h, s, deck, proofs)
    require(status.keys() == proofs.keys(), 'unexpected proof keys')
    print(' tests', len(status), 'yes/no/unknown', *(Counter(status.values())[x] for x in '+-?'))
    return status


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('host')
    parser.add_argument('proofs')
    args = parser.parse_args()
    check(load(args.host), load(args.proofs))
