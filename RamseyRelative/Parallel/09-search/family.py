"""Complete bridge search and two extension lemmas, no external libraries."""
from functools import cache
from itertools import combinations

from compact import compact
from decide import edits, independent, replay
from host import adjacency, bits, free, pack, read_host, require, safe_sets, safe_witness

CORE = pack(range(6, 60))
# K at u,w and T at t. The two lists correspond to distinct signed exteriors.
PROTECT = [
    ([6, 7, 8, 9, 11, 35, 48, 53], [10, 23, 27, 28, 38, 39, 40, 50]),
    ([14, 15, 18, 20, 29, 41, 45, 46], [21, 27, 28, 30, 49, 50, 51, 52])
]


def base():
    data = compact()
    data.update(n=60, terminal=list(range(60)), cap=22)
    data['edges'].remove([60, 61])
    return data


def connected(g, domain):
    reach = domain & -domain
    while True:
        before = reach
        for i in bits(reach):
            reach |= g[i] & domain
        if before == reach:
            return reach == domain


def fan_search():
    data = base()
    info = read_host(data)
    E = {tuple(e) for e in data['edges']}
    B = E - {(i, j) for i, j, _ in data['sign']}
    tri = [t for t in combinations(range(60), 3)
           if all(e in E for e in combinations(t, 2))]
    maxima = list(safe_sets(adjacency(60, B), tri, pack(range(60)), 22))
    needs = sorted({t & CORE for t in maxima})
    print('Base safe maxima, distinct exterior parts', len(maxima), len(needs))

    # In state (pool, unmet), only sets still disjoint from every chosen
    # point incur obligations. The bit indexed by t records one such set.
    graph = adjacency(60, E)
    # A separate pair works for every good signing. Its bound uses
    # ambient safety of old core subsets only, before any rewiring.
    R = pack([10, 16, 17, 18, 19, 30, 32, 34, 41, 47, 48, 52, 53, 54])
    S = pack([6, 7, 14, 15, 20, 21, 31, 49, 50, 51])
    require(not R & S, 'disjoint pair')
    for r in (R, S):
        require(not r & ~CORE and free(graph, r), 'ambient independent row')
        require(safe_witness(adjacency(60, B), tri, CORE & ~r, 19) is None,
                'ambient row bound')
    print('Ambient rows R,S both hit every safe 19-set in the core')
    hit = [pack(j for j, t in enumerate(needs) if t >> i & 1) for i in range(60)]

    @cache
    def partition(pool, unmet):
        if not pool:
            return 1, int(not unmet)
        i = max(bits(pool), key=lambda x: (graph[x] & pool).bit_count())
        rest = pool ^ (1 << i)
        a, b = partition(rest, unmet)
        u, v = partition(rest & ~graph[i], unmet & ~hit[i])
        return a+u, b+v

    all_sets, keep = partition(CORE, (1 << len(needs))-1)
    print('Independent neighbourhoods, capped, rejected', all_sets, keep, all_sets-keep)
    require(all(needs) and keep > 0, 'nonempty neighbourhood')
    # Independent direct check by enumerating every candidate neighbourhood.
    def count(pool, live):
        good = int(not live)
        total = 1
        while pool:
            z = pool & -pool
            pool ^= z
            i = z.bit_length()-1
            a, b = count(pool & ~graph[i], live & ~hit[i])
            total += a
            good += b
        return total, good

    require(count(CORE, (1 << len(needs))-1) == (all_sets, keep), 'count')
    for s, (g, shores) in enumerate(info['sides']):
        require(connected(g, CORE), 'disconnected core')
        tops = list(independent(g, CORE, 21))
        for A, D in shores:
            require(any(not t & ~(A | D) for t in tops), 'missing forced edge witness')
        K, T = map(pack, PROTECT[s])
        require(not K & T and not (K | T) & ~CORE and free(g, K) and free(g, T),
                'protection rows')
        bounds = []
        for row, k in [(K, 17), (T, 18)]:
            require(safe_witness(g, [], CORE & ~row, k) is None, 'residual rank')
            bounds.append(next(j for j in range(k-1, -1, -1)
                               if next(independent(g, CORE & ~row, j), None) is not None))
        print('Sign, core tops, residual ranks off K and off T', s, len(tops), *bounds)
    print('Connected accepted hosts x orientation/edit tests', keep, 'x',
          sum(1 for g, sh in info['sides'] for r in sh for e in edits(*r)))


def maximal(g, P):
    """All maximal independent sets via pivoted Bron-Kerbosch in the complement."""
    def visit(pool, seen, chosen):
        if not pool:
            if not seen:
                yield chosen
            return
        v = min(bits(pool | seen), key=lambda i: (g[i] & pool).bit_count())
        for i in bits(pool & (g[v] | (1 << v))):
            z = 1 << i
            pool ^= z
            yield from visit(pool & ~g[i], seen & ~g[i], chosen | z)
            seen |= z
    yield from visit(P, 0, 0)


def release():
    info = read_host(base())
    print('Sign, anchor shore, opposite row, shared label, candidates, min rank, K')
    for s, (g, shores) in enumerate(info['sides']):
        for d, (a, z) in enumerate(shores):
            for j, D in enumerate(shores[1-d]):
                h = D & (a | z)
                require(h.bit_count() == 1 and not a & z & h, 'not a single release')
                choices = sorted(maximal(g, CORE & ~D), key=int.bit_count, reverse=True)
                r, K = 21, 0
                for row in choices:
                    require(free(g, row) and not D & row, 'trial row')
                    while next(independent(g, CORE & ~row, r), None) is None:
                        r, K = r-1, row
                require(r <= 17 and safe_witness(g, [], CORE & ~K, r+1) is None,
                        'residual check')
                replay(g, CORE, 22, a & ~h, z & ~h,
                       {'rows': [a & ~h, 0, z & ~h, K, D, K, D]})
                print(s, d, j, next(bits(h)), len(choices), r, list(bits(K)))


if __name__ == '__main__':
    fan_search()
    release()
