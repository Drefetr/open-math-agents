"""Small exact tests. Graphs are symmetric tuples of adjacency bitmasks."""
from functools import cache
from itertools import combinations, combinations_with_replacement


def points(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def graph(n, edges):
    g = [0]*n
    for x, y in edges:
        assert x != y
        g[x] |= 1 << y
        g[y] |= 1 << x
    return tuple(g)


def independent(h, s):
    return all(not (h[x] & s) for x in points(s))


def triangle_free(h):
    return all(independent(h, r) for r in h)


def sets(h):
    yield from (s for s in range(1 << len(h)) if independent(h, s))


def lists(h, c):
    traces = tuple(sets(h))
    assert max(map(int.bit_count, traces)) <= c
    return tuple(tuple(s for s in traces if s.bit_count() == c-j) for j in range(3))


def hits(row, demands):
    return all(row & s for s in demands)


def realise(h, ranks, rows):
    """Return one edge set, or None. Handles arbitrary proposed rows."""
    assert len(rows) in (2, 3)
    tops, nears, lower = ranks
    if any(not independent(h, r) or not hits(r, tops) for r in rows):
        return None
    edges = set()
    legal = []
    for i, j in combinations(range(len(rows)), 2):
        a, b = rows[i], rows[j]
        if not a & b:
            legal.append((i, j))
        if not hits(a | b, nears):
            if a & b:
                return None
            edges.add((i, j))
    if len(edges) == 3:
        return None
    if edges or len(rows) == 2:
        return edges
    if legal:
        return {legal[0]}
    a, b, c = rows
    return set() if hits(a | b | c, lower) else None


def last(h, ranks, a, b, edge, neighbours):
    """Project the exact remaining demands of a feasible fixed pair."""
    assert neighbours in range(4) and not (edge and neighbours == 3)
    domain = (1 << len(h))-1
    demands = list(ranks[0])
    for i, row in enumerate((a, b)):
        if neighbours >> i & 1:
            domain &= ~row
        else:
            demands.extend(s for s in ranks[1] if not row & s)
    if not edge and not neighbours:
        demands.extend(s for s in ranks[2] if not (a | b) & s)
    return domain, {s & domain for s in demands}


def profile(h, rows):
    """Maximum rank at each exact availability mask, including the empty trace."""
    lost = [sum(1 << j for j, row in enumerate(rows) if row >> v & 1)
            for v in range(len(h))]

    @cache
    def visit(p, available):
        if not p:
            return {available: 0}
        v = next(points(p))
        rest = p ^ (1 << v)
        out = visit(rest, available).copy()
        for s, k in visit(rest & ~h[v], available & ~lost[v]).items():
            out[s] = max(out.get(s, -1), k+1)
        return out

    return visit((1 << len(h))-1, (1 << len(rows))-1)


def matched_rank(table, rows, left):
    """Complete all legal cross edges. left is the bitmask of the first part."""
    @cache
    def nu(l, r):
        if not l:
            return 0
        i = next(points(l))
        rest = l ^ (1 << i)
        value = nu(rest, r)
        for j in points(r):
            if not rows[i] & rows[j]:
                value = max(value, 1+nu(rest, r ^ (1 << j)))
        return value

    return max(k + s.bit_count() - nu(s & left, s & ~left) for s, k in table.items())


def glue(h, rows, edges):
    n = len(h)
    old = [(i, j) for i, r in enumerate(h) for j in points(r) if i < j]
    spokes = [(n+i, j) for i, r in enumerate(rows) for j in points(r)]
    return graph(n+len(rows), old + spokes + [(n+i, n+j) for i, j in edges])


def direct(g, cap):
    if not triangle_free(g):
        return False
    return not any(independent(g, sum(1 << x for x in subset))
                   for subset in combinations(range(len(g)), cap+1))


def check(h, cap):
    # All multisets of independent top-hitting rows. The full graph check
    # enumerates vertex subsets and new graphs without the trace rules.
    ranks = lists(h, cap)
    options = [s for s in sets(h) if hits(s, ranks[0])]
    count = [0, 0, 0, 0]
    for d in (2, 3):
        pairs = list(combinations(range(d), 2))
        for rows in combinations_with_replacement(options, d):
            result = realise(h, ranks, rows)
            valid = []
            for m in range(1 << len(pairs)):
                edges = {pairs[i] for i in points(m)}
                if direct(glue(h, rows, edges), cap):
                    valid.append(edges)
            assert (result in valid) if valid else result is None
            counts = profile(h, rows)
            assert bool(valid) == any(matched_rank(counts, rows, l) <= cap
                                      for l in range(1 << (d-1)))
            count[2*d-4] += 1
            count[2*d-3] += bool(valid)
            if d == 3:
                a, b, r = rows
                for e in (0, 1):
                    pair = {(0, 1)} if e else set()
                    if not direct(glue(h, (a, b), pair), cap):
                        continue
                    for l in range(3 if e else 4):
                        allowed, demands = last(h, ranks, a, b, e, l)
                        edges = pair | {(j, 2) for j in points(l)}
                        assert (not r & ~allowed and hits(r, demands)) == (edges in valid)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # All tight five-vertex types up to relabelling are stars plus isolates.
    tests = [graph(5, [(0, j) for j in range(1, size+1)]) for size in range(1, 5)]
    tests.append(graph(5, [(0, 1), (2, 3)]))
    results = [check(h, 4) for h in tests]
    print("five old vertices, cap 4, cases", len(results),
          "pairs/pass triples/pass", *map(sum, zip(*results)))
    # A nonextendible near and a nonextendible lower trace, respectively.
    for l in (3, 2):
        h = graph(4+l, [(x, y) for x in range(4) for y in range(4, 4+l)])
        r = (1 << l)-1 << 4
        assert r in lists(h, 4)[4-l] and not any(r & t == r for t in lists(h, 4)[0])
        print("K(4,%s) pairs/pass triples/pass" % l, *check(h, 4))

    h = graph(5, [(i, (i+1) % 5) for i in range(5)])
    for d in (4, 5, 6):
        rows = tuple(h[j % 5] for j in range(d))
        table = profile(h, rows)
        for left in range(1 << d):
            edges = {(i, j) for i, j in combinations(range(d), 2)
                     if ((left >> i) ^ (left >> j)) & 1 and not rows[i] & rows[j]}
            full = glue(h, rows, edges)
            assert triangle_free(full)
            assert matched_rank(table, rows, left) == max(map(int.bit_count, sets(full)))
        print("variable debt", d, "availability masks", len(table), "cuts", 1 << d)
