"""Finite independent controls for Debt. No imports from the synthesis or solver."""
from itertools import combinations, permutations, product


def require(test):
    if not test:
        raise ValueError('debt control failed')


def bits(a):
    while a:
        x = a & -a
        yield x.bit_length() - 1
        a ^= x


def union(rows, subset):
    value = 0
    for i in bits(subset):
        value |= rows[i]
    return value


def pentagons():
    # A spoke word fails exactly when a link edge and both spokes agree.
    link = []
    for s, rim in enumerate(((0, 1, 2, 3, 4), (0, 5, 6, 7, 8))):
        for j, x in enumerate(rim):
            link.append((x, rim[(j+1) % 5], s ^ (j % 2)))
    words = [[] for _ in link]
    for word in product(range(2), repeat=9):
        bad = [i for i, (x, y, s) in enumerate(link) if word[x] == word[y] == s]
        require(bad)
        if len(bad) == 1:
            words[bad[0]].append(word)
    require(all(words))
    print('one violation, edge indices 0..9', [len(w) for w in words])
    print('first witnesses', *[''.join(map(str, w[0])) for w in words])
    return link, [w[0] for w in words]


def edges(r, full, pi, arcs):
    # Vertices 7*i to 7*i+6 are x y z u v w t.
    local = ((0, 1), (1, 2), (2, 4), (1, 6), (3, 4), (4, 5), (5, 6), (6, 3))
    for i, j in enumerate(pi):
        for x, y in local:
            yield 7*i+x, 7*i+y
        if full >> i & 1:
            yield 7*i, 7*i+4
        for x, y in ((1, 4), (1, 6), (4, 1), (4, 3)):
            yield 7*i+x, 7*j+y
    for i, j in arcs:
        yield 7*i+5, 7*j+2


def supported_scores(r, full, pi, arcs):
    """Enumerate independent subsets directly on the combined site graph."""
    graph = [0]*(7*r)
    for u, v in edges(r, full, pi, arcs):
        graph[u] |= 1 << v
        graph[v] |= 1 << u
    require(all(not graph[x] & row for row in graph for x in bits(row)))
    # Use the weaker abstract price in 20 §3, even at t.
    price = [2 if any(m & p == p for p in (5, 40, 33, 65)) else int(bool(m & 109))
             for m in range(128)]  # xz,uw,xw,xt and xzuwt
    best = [-r-1]*(1 << r)
    visits = 0

    def visit(i, allowed, score, used):
        nonlocal visits
        if i == r:
            best[used] = max(best[used], score)
            visits += 1
            return
        # Generate by the least included vertex in this block, or skip it.
        def local(mask, left):
            visit(i+1, left, score+mask.bit_count()-1-price[mask],
                  used | ((1 << i) if mask & 40 else 0))
            block = left & (127 << (7*i))
            while block:
                x = block & -block
                block ^= x
                left ^= x
                local(mask | (x >> (7*i)), left & ~graph[x.bit_length()-1])
        local(0, allowed)
    visit(0, (1 << (7*r))-1, 0, 0)
    return best, visits


def check_scores(r):
    ids = range(r)
    pairs = list(combinations(ids, 2))
    orders = [p for p in permutations(ids) if all(i != p[i] for i in ids)]
    require(len(orders) == {2: 1, 3: 2, 4: 9}[r])
    runs = leaves = 0
    if r == 4:
        # One mixed pattern per derangement, including paired swaps.
        cases = [(p, (3*k+5) % 16, [(0, 1), (2, 1), (3, 2), (3, 0)])
                 for k, p in enumerate(orders)]
    else:
        cases = ((p, m, [e[::d] for e, d in zip(pairs, dirs) if d])
                 for p, m, dirs in product(orders, range(1 << r),
                                           product((-1, 0, 1), repeat=len(pairs))))
    for pi, full, arcs in cases:
        best, count = supported_scores(r, full, pi, arcs)
        # Independent second calculation. For each upper bound U on the
        # blocks using u or w, the attainable excess must be alpha(Gamma[U]).
        independent = [a for a in range(1 << r)
                       if all(not (a >> i & a >> j & 1) for i, j in arcs)]
        for u in range(1 << r):
            rhs = max(a.bit_count() for a in independent if not a & ~u)
            require(max(v for mask, v in enumerate(best) if not mask & ~u) == rhs)
        runs += 1
        leaves += count
    print('blocks, combined graphs, independent site selections', r, runs, leaves)


def menus():
    # Check the singleton reduction, the all-label optimum, and joint Hall
    # via distinct representatives, independently of site enumeration.
    r = 3
    cases = 0
    for flags in range(8):
        es = [e for k, e in enumerate(combinations(range(r), 2)) if flags >> k & 1]
        ind = [a for a in range(8) if all(not (a >> i & a >> j & 1) for i, j in es)]
        for lists in product(range(1, 8), repeat=r):
            u = {a: union(lists, a) for a in ind}
            orig = max(a.bit_count()-u[a].bit_count() for a in ind)
            for reservation in range(1, 8):
                single = [1 << j for j in bits(reservation)]
                all_labels = [7]*len(single)
                for extra in (single, all_labels):
                    b = [union(extra, x) for x in range(1 << len(extra))]
                    loss = max(a.bit_count()+x.bit_count()-(u[a] | v).bit_count()
                               for a in ind for x, v in enumerate(b))
                    if extra is single:
                        require(loss == max(a.bit_count()-(u[a] & ~reservation).bit_count()
                                            for a in ind))
                    else:
                        require(loss == max(orig, max(map(int.bit_count, ind))+len(extra)-r))
                    def cover(a):
                        family = [lists[i] for i in bits(a)] + extra
                        return any(all(row >> j & 1 for row, j in zip(family, choice))
                                   for choice in permutations(range(r), len(family)))
                    require((loss == 0) == all(cover(a) for a in ind))
                    cases += 1
    print('singleton / all-label menu checks', cases)


if __name__ == '__main__':
    pentagons()
    for r in (2, 3, 4):
        check_scores(r)
    menus()
