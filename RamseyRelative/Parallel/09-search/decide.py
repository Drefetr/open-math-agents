"""Exact Boolean row search and independent proof replay. Python 3.10+."""
from host import adjacency, bits, free, pack, read_host, require, safe_witness

SITES = 'xyzuvwt'
LINKS = ('xy', 'yz', 'xv', 'zv', 'yt', 'uv', 'vw', 'wt', 'tu')
EDGES = tuple(tuple(map(SITES.index, e)) for e in LINKS)
SITE = adjacency(7, EDGES)
SETS = sorted((s for s in range(128) if free(SITE, s)),
              key=lambda s: (s != 18, s.bit_count(), s))


def independent(g, pool, k):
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
    for a in independent(g, rest & ~g[i], k-1):
        yield a | bit
    yield from independent(g, rest, k)


def edits(A, D):
    yield 'keep', A, D
    for i in bits(A):
        yield f'x-{i}', A ^ (1 << i), D
    for i in bits(D):
        yield f'z-{i}', A, D ^ (1 << i)


def deck(g, P, C):
    # alpha <= C-1 has been checked.
    return {k: tuple(independent(g, P, k)) for k in range(C-3, C)}


def solve(g, P, C, ranks, A, D, outside=0):
    """outside=1,2 asks for that many independent outside rows.
    Otherwise solve the seven-site problem with the stated two fixed rows.
    The bit at offset i*n+j is membership of label j in row i.
    """
    n = len(g)
    require(outside in (0, 1, 2), 'mode')
    count = outside or 7
    fixed = {} if outside else {0: A, 2: D}
    allow, chosen = 0, 0
    block = [0] * (count*n)
    for i in range(count):
        neighbors = () if outside else tuple(bits(SITE[i]))
        for j in bits(P):
            block[i*n+j] = ((g[j] & P) << (i*n)) | pack(r*n+j for r in neighbors)
        if i in fixed:
            require(free(g, fixed[i]) and not fixed[i] & ~P, 'anchor')
            chosen |= fixed[i] << (n*i)
        else:
            domain = P & ~(A | D) if outside else P
            allow |= domain << (n*i)
    for v in bits(chosen):
        allow &= ~block[v]

    clauses = {}
    for s in ([(1 << outside) - 1] if outside else SETS):
        k = C-1 if outside else C+1-s.bit_count()
        if k < 0:
            k = 0  # overfull S fails already with the empty trace
        if k > P.bit_count() or k >= C:
            continue  # the checked exterior rank makes these families empty
        for trace in ranks[k]:
            if any(trace & row for i, row in fixed.items() if s >> i & 1):
                continue
            atoms = sum(trace << (i*n) for i in bits(s))
            clauses.setdefault(atoms & allow, (s, trace))

    def search(live, available, yes):
        if not live:
            return {'rows': [(yes >> (i*n)) & P for i in range(count)]}
        # Record a split variable or a falsified source clause.
        shortest = min(live, key=lambda a: (a & available).bit_count())
        options = shortest & available
        if not options:
            return list(clauses[shortest])
        v = max(bits(options), key=lambda x: sum(bool(a & (1 << x)) for a in live))
        b = 1 << v
        first = search([a for a in live if not a & b],
                       available & ~(block[v] | b), yes | b)
        if isinstance(first, dict):
            return first
        second = search(live, available ^ b, yes)
        if isinstance(second, dict):
            return second
        return [*divmod(v, n), first, second]

    tree = search(list(clauses), allow, chosen)
    return tree if isinstance(tree, dict) else {'refutation': tree}


def replay(g, P, C, A, D, result, outside=0):
    """Check a result without building clauses, a deck or a SAT instance."""
    require(outside in (0, 1, 2), 'mode')
    size = outside or 7
    edges = [] if outside else EDGES
    fixed = {} if outside else {0: A, 2: D}
    scope = P & ~(A | D) if outside else P
    require(all(free(g, r) and not r & ~P for r in fixed.values()), 'fixed')
    if set(result) == {'rows'}:
        rows = result['rows']
        require(len(rows) == size, 'row count')
        require(all(type(r) is int and 0 <= r and not r & ~scope and free(g, r)
                    for r in rows), 'invalid row')
        require(all(rows[i] == x for i, x in fixed.items()), 'wrong edit')
        if outside:
            remaining = P
            for r in rows:
                remaining &= ~r
            require(safe_witness(g, [], remaining, C-1) is None, 'missed top')
        else:
            n = len(g)
            new = [(n+i, n+j) for i, j in edges]
            new += [(n+i, j) for i, r in enumerate(rows) for j in bits(r)]
            full = tuple(a | b for a, b in zip(g+(0,)*7, adjacency(n+7, new)))
            domain = P | (127 << n)
            require(all(free(full, full[i]) for i in bits(domain)), 'new triangle')
            require(safe_witness(full, [], domain, C+1) is None, 'new cap')
            require(rows[1].bit_count() <= C-3 and rows[4].bit_count() <= C-4,
                    'neighbour bound')
        return True

    require(set(result) == {'refutation'}, 'certificate type')
    rows = [fixed.get(i, 0) for i in range(size)]
    excluded = [0] * size

    def possible(i, j):
        z = 1 << j
        return (i not in fixed and z & scope and
                not z & (rows[i] | excluded[i]) and not g[j] & rows[i] and
                all(not z & rows[a+b-i] for a, b in edges if i in (a, b)))

    def verify(t):
        require(isinstance(t, list) and len(t) in (2, 4), 'node')
        i, j = t[:2]
        require(type(i) is int and type(j) is int and i >= 0 and j >= 0, 'indices')
        if len(t) == 4:
            require(i < size and j < len(g) and possible(i, j), 'bad split')
            rows[i] |= 1 << j
            verify(t[2])
            rows[i] ^= 1 << j
            excluded[i] |= 1 << j
            verify(t[3])
            excluded[i] ^= 1 << j
            return
        s, trace = i, j
        require(s < (1 << size) and not trace & ~P and free(g, trace), 'leaf sets')
        if outside:
            require(s == (1 << size)-1 and trace.bit_count() == C-1, 'top size')
        else:
            require(all(not (s >> a & 1 and s >> b & 1) for a, b in edges), 'sites')
            require(trace.bit_count()+s.bit_count() >= C+1, 'leaf rank')
        for r in bits(s):
            require(not rows[r] & trace and not any(possible(r, k) for k in bits(trace)),
                    'unproved conflict')

    verify(result['refutation'])
    return False


def run(data, supplied=None):
    """Reconstruct the exact list of questions before generation or replay."""
    h = read_host(data)
    C, P = h['cap'], h['P']
    out = {}
    for s, (g, shores) in enumerate(h['sides']):
        ranks = deck(g, P, C) if supplied is None else None
        for d, (a, ap) in enumerate(shores):
            if ranks is not None:
                require(all(t & a and t & ap for t in ranks[C-1]), 'old top')
                require(all(t & (a | ap) for t in ranks[C-2]), 'old near')
            prefix = f'{s}/{d}/'
            cases = [('ind', a, ap, 1), ('bip', a, ap, 2)]
            cases += [(name, A, D, 0) for name, A, D in edits(a, ap)]
            for name, A, D, mode in cases:
                key = prefix + name
                res = (solve(g, P, C, ranks, A, D, mode) if supplied is None
                       else supplied[key])
                replay(g, P, C, A, D, res, mode)
                out[key] = res
    require(supplied is None or supplied.keys() == out.keys(), 'coverage')
    return out


if __name__ == '__main__':
    import json
    import argparse
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--verify', type=Path, help='replay a JSON result file')
    args = parser.parse_args()
    instance = json.loads(args.input.read_text())
    if args.verify:
        result = run(instance, json.loads(args.verify.read_text()))
        print('verified', len(result), 'tests')
    else:
        print(json.dumps(run(instance), sort_keys=True))
