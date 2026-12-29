"""Generate rr45 certificates. No external solver. See README.md for the schema."""
import argparse
from itertools import combinations, product
import json

from instance import load, parse, pairs, require


def independent(adj, pool, row=0):
    yield row
    while pool:
        bit = pool & -pool
        pool -= bit
        yield from independent(adj, pool & ~adj[bit.bit_length()-1], row | bit)


def prepare(n, cap, edges):
    adj = [0]*n
    for a, b in sorted(edges):
        common = adj[a] & adj[b]
        if common:
            return -((1 << a) | (1 << b) | (common & -common))
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    deck = []
    for r in independent(adj, (1 << n)-1):
        if r.bit_count() > cap:
            return r
        deck.append(r)
    top, near, low = ([r for r in deck if r.bit_count() == k]
                      for k in (cap, cap-1, cap-2))
    rows = sorted(r for r in deck if all(t & r for t in top))
    return rows, near, low


def valid_pair(old, keep):
    rows, near, _ = old
    a, b = keep['rows']
    return (a in rows and b in rows and
            (not a & b if keep['L'] else all((a | b) & t for t in near)))


def decide(old, size, keep=None):
    """Negative integers encode triangles, positive integers old overflows."""
    if type(old) is int:
        return old
    rows, near, low = old
    count = len(rows)
    if keep is not None:
        if not valid_pair(old, keep):
            return 'fixed'
        fixed = tuple(rows.index(a) for a in keep['rows'])
    misses = [sum(1 << t for t, mask in enumerate(near) if not r & mask) for r in rows]
    force, lower = [], []

    def forced(i, j):
        return bool(misses[i] & misses[j])

    prefixes = [fixed] if keep is not None else (
        (i, j) for i in range(count) for j in range(i, count))
    for i, j in prefixes:
        a, b = rows[i], rows[j]
        ab = keep['L'] if keep is not None else int(forced(i, j))
        if ab and a & b:
            continue
        if size == 2:
            return {'rows': [a, b], 'L': ab}
        for k in range(0 if keep is not None else j, count):
            c = rows[k]
            ac, bc = forced(i, k), forced(j, k)
            if (ac and a & c) or (bc and b & c) or (ab and ac and bc):
                continue
            L = ab + 2*ac + 4*bc
            if not L:
                if keep is None and not a & b:
                    L = 1
                elif not a & c:
                    L = 2
                elif not b & c:
                    L = 4
                else:
                    bad = next((t for t in low if not t & (a | b | c)), None)
                    if bad is not None:
                        lower.append([i, j, k, bad])
                        continue
            return {'rows': [a, b, c], 'L': L}
    for i in range(count):
        force.append(sum(1 << j for j in range(i, count) if forced(i, j)))
    return [rows, force, lower]


def classes(n, edges):
    E = sorted(edges)
    I = [e for e in combinations(range(n), 2) if e not in edges]
    return {'0': [()], 'E': [(p,) for p in E], 'I': [(p,) for p in I],
            'EE': combinations(E, 2), 'EI': product(E, I), 'II': combinations(I, 2)}


def search_side(side, keep, census=False, limit=None):
    n, cap = side['n'], side['cap']
    edges = pairs(side['edges'], n)
    initial = prepare(n, cap, edges)
    require(type(initial) is tuple, 'illegal starting side')
    if keep is not None:
        require(set(keep) == {'rows', 'L'} and type(keep['L']) is int
                and keep['L'] in (0, 1) and type(keep['rows']) is list
                and len(keep['rows']) == 2 and all(type(r) is int for r in keep['rows']),
                'pair input')
        require(valid_pair(initial, keep), 'unsuccessful prescribed pair')
    out = {}

    def test(domain, size, prescription):
        leaves = []
        for index, changes in enumerate(domain):
            if limit is not None and index >= limit:
                return '?'
            old = prepare(n, cap, edges.symmetric_difference(changes)) if changes else initial
            leaf = decide(old, size, prescription)
            if type(leaf) is dict:
                leaf['edit'] = [list(e) for e in changes]
                if not census:
                    return leaf
            leaves.append(leaf)
        return leaves

    out['pair'] = test([()], 2, None)
    for prefix, fixed in [('free', None)] + ([('keep', keep)] if keep else []):
        for key, domain in classes(n, edges).items():
            out[prefix + '/' + key] = test(domain, 3, fixed)
    return out


def search(data, census=False, limit=None):
    require(limit is None or type(limit) is int and limit >= 0, 'negative limit')
    try:
        mode, cases = parse(data)
        return {'format': 'rr45-v1', 'mode': mode,
                'sides': [search_side(s, p, census, limit) for s, p, _, _ in cases]}
    except (TimeoutError, RecursionError):
        return '?'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('--census', action='store_true', help='certify every edit set even after success')
    parser.add_argument('--limit', type=int, help='maximum old graphs per test, default exhaustive')
    args = parser.parse_args()
    print(json.dumps(search(load(args.input), args.census, args.limit), separators=(',', ':')))
