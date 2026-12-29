"""Generate proofs of all tests, with no solver dependency. Python 3.10+."""
import argparse
import json
from pathlib import Path

from host import adjacency, bits, free, read_host, require

# The nine representatives, in the order of 06-topology §1.
TYPES = (
    '01 02 13 24 34 56',
    '01 02 03 14 25 36 45',
    '01 02 13 24 35 46 56',
    '01 02 03 14 15 24 26 56',
    '01 02 03 14 15 24 36 56',
    '01 02 03 14 25 36 45 46',
    '01 02 03 14 15 24 25 36 46',
    '01 02 03 14 15 24 26 35 56',
    '01 02 03 14 15 24 25 34 36 56',
)
ORDER = 'xyzuvwt'
DIRECT = [(ORDER.index(a), ORDER.index(b)) for a, b in
          'xy yz xv zv yt uv vw wt tu'.split()]
CUT = [e for e in DIRECT if e != (0, 4)]


# Rank enumeration from 09-search/decide.py (7bca6a1eb3).
def independent(g, pool, k):
    if len(g) == 920 and k >= 218:
        from group_search import independent as grouped_independent
        yield from grouped_independent(g, pool, k, plain_independent)
    else:
        yield from plain_independent(g, pool, k)


def plain_independent(g, pool, k):
    """All independent k-sets by binary include/exclude."""
    if k < 0 or pool.bit_count() < k:
        return
    if not k:
        yield 0
        return
    if k == 1:
        for i in bits(pool):
            yield 1 << i
        return
    if pool.bit_count() > 20:
        left, bound = pool, pool.bit_count()
        while left:
            x = left & -left
            left ^= x
            mates = g[x.bit_length()-1] & left
            if mates:
                left ^= mates & -mates
                bound -= 1
                if bound < k:
                    return
        i = max(bits(pool), key=lambda j: (g[j] & pool).bit_count())
    else:
        i = (pool & -pool).bit_length()-1
    bit = 1 << i
    rest = pool ^ bit
    for a in plain_independent(g, rest & ~g[i], k-1):
        yield a | bit
    yield from plain_independent(g, rest, k)


class Traces:
    """Index each label by a bitset of trace numbers."""

    def __init__(self, graph, domain, ranks):
        self.graph = graph
        self.deck = {}
        self.hit = {}
        for k in ranks:
            traces = list(independent(graph, domain, k))
            self.deck[k] = traces
            columns = [bytearray((len(traces)+7)//8) for _ in graph]
            for j, t in enumerate(traces):
                for v in bits(t):
                    columns[v][j//8] |= 1 << (j % 8)
            self.hit[k] = [int.from_bytes(col, 'little') for col in columns]


class Limit(Exception):
    pass


def prove(idx, size, edges, demands, fixed, scope, budget, t_domain=None, limit=None):
    """Branch on memberships. Leaves refer to source sets, not clause IDs."""
    graph, deck = idx.graph, idx.deck
    rows = [fixed.get(i, 0) for i in range(size)]
    site = adjacency(size, edges)
    avail = [0 if i in fixed else scope for i in range(size)]
    for i, row in enumerate(rows):
        for j in bits(site[i]):
            avail[j] &= ~row
    if t_domain is not None:
        avail[6] &= t_domain
    if limit == 0:
        avail[6] = 0
    hit = {k: [0]*size for k in deck}
    for k in deck:
        for i, row in enumerate(rows):
            for v in bits(row):
                hit[k][i] |= idx.hit[k][v]
    highest = max(deck)
    tasks = [(s, k, list(bits(s)), (1 << len(deck[k]))-1)
             for s, k in demands if deck[k]]
    nodes = 0

    def branch():
        nonlocal nodes
        nodes += 1
        if budget and nodes > budget:
            raise Limit
        # Inspect all missed tops and xvt nears, and one per other
        # site mask. An early success requires *no* missed clauses.
        best = None
        for s, k, sites, family in tasks:
            miss = family
            for i in sites:
                miss &= ~hit[k][i]
            if not miss:
                continue
            while miss:
                t = deck[k][(miss & -miss).bit_length()-1]
                length = sum((avail[i] & t).bit_count() for i in sites)
                if not length:
                    return [s, t]
                if best is None or length < best[0]:
                    best = length, sites, t
                if k != highest and s != 81:
                    break
                miss &= miss-1
        if best is None:
            return {'rows': rows[:]}
        _, sites, t = best

        def score(atom):
            i, v = atom
            return sum((idx.hit[k][v] & ~hit[k][i]).bit_count() for k in deck)
        i, v = max(((i, v) for i in sites for v in bits(avail[i] & t)), key=score)
        bit = 1 << v
        before = avail[:]
        saved = {k: hit[k][i] for k in deck}
        for k in deck:
            hit[k][i] |= idx.hit[k][v]
        rows[i] |= bit
        avail[i] &= ~(graph[v] | bit)
        if i == 6 and limit is not None:
            require(rows[i].bit_count() <= limit, 'overflow in search')
            if rows[i].bit_count() == limit:
                avail[i] = 0
        for j in bits(site[i]):
            avail[j] &= ~bit
        yes = branch()
        if isinstance(yes, dict):
            return yes
        avail[:] = before
        rows[i] ^= bit
        for k in deck:
            hit[k][i] = saved[k]
        avail[i] ^= bit
        no = branch()
        avail[i] ^= bit
        return no if isinstance(no, dict) else [i, v, yes, no]

    try:
        result = branch()
    except (Limit, RecursionError):
        return {'unknown': True}
    return result if isinstance(result, dict) else {'no': result}


REPEAT = [(i, j) for i in range(3) for j in (3, 4)] + [(0, 5), (1, 6), (5, 6)]


def search(data, budget=0, bound=None):
    h = read_host(data)
    C, P = h['cap'], h['P']
    proof = {}
    for s, (g, shores, H) in enumerate(h['sides']):
        idx = Traces(g, P, (C-1, C-2, C-3))
        full = Traces(H, h['F'], (C,))
        proof[f'{s}/whole'] = prove(full, 1, [], [(1, C)], {}, h['F'], budget)
        E = H[h['p']] & P

        def repair(key, edges, fixed, domain=None, limit=None):
            site = adjacency(7, edges)
            require(all(free(site, adj) for adj in site), 'site triangle')
            tests = []
            for mask in range(128):
                k = C+1-mask.bit_count()
                if free(site, mask) and k < C:
                    require(k in idx.deck, 'unhandled rank')
                    tests.append((mask, k))
            if edges == CUT:
                # A refutation using only xvt already rules out any Y,U,W.
                gate = prove(idx, 7, edges, [(81, C-2)], fixed, P,
                             min(10000, budget or 10000), domain, limit)
                if 'no' in gate:
                    proof[f'{s}/{key}'] = gate
                    return
            proof[f'{s}/{key}'] = prove(idx, 7, edges, tests, fixed, P,
                                        budget, domain, limit)

        repair('direct', DIRECT, {})
        for j, spec in enumerate(TYPES, 1):
            repair(f'type{j}', [tuple(map(int, e)) for e in spec.split()], {})
        for d, (a, z) in enumerate(shores):
            for name, count in [('ind', 1), ('bip', 2)]:
                proof[f'{s}/{d}/{name}'] = prove(
                    idx, count, [], [((1 << count)-1, C-1)], {}, P & ~(a | z), budget)
            for o, (x, y) in enumerate(((a, z), (z, a))):
                key = f'{d}/{o}/'
                fixed = {0: x, 2: y}
                repair(key+'empty', CUT, {**fixed, 1: 0}, P, 0)
                repair(key+'zero', CUT, fixed, P, 0)
                repair(key+'one', CUT, fixed, P, 1)
                repair(key+'E1', CUT, fixed, E, 1)
                repair(key+'E', CUT, fixed, E)
                repair(key+'five', CUT, fixed)
                if bound is not None:
                    repair(key+'price', CUT, fixed, P, bound)
                    repair(key+'priceE', CUT, fixed, E, bound)
                # No Y,V supplied. They can share an isolated label.
                repair(key+'repeat', REPEAT, {0: x, 1: x, 2: y})
    return {'format': 'rr33-v1', 'bound': bound, 'tests': proof}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('host', type=Path)
    p.add_argument('--nodes', type=int, default=0, help='per decision tree, 0 unlimited')
    p.add_argument('--bound', type=int, help='also test both domains at this budget')
    args = p.parse_args()
    require(args.nodes >= 0 and (args.bound is None or args.bound >= 0), 'limits')
    out = search(json.loads(args.host.read_text()), args.nodes, args.bound)
    print(json.dumps(out, separators=(',', ':'), sort_keys=True))
