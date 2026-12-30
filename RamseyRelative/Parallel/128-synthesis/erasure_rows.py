"""Elimination truth tables and compressed checks for ErasureRows.md."""
from itertools import combinations, product


def elimination():
    # Every column neighbour is classified by the two possible reasons
    # to pin it. Row cells are assigned before the column is restored.
    count = 0
    for leaves in range(1, 5):
        # Include an isolated neighbour as well.
        k = leaves + 2
        for pins in product(range(4), repeat=k):
            request = [bool(p & 1) for p in pins]
            forbid = [bool(p & 2) for p in pins]
            direct = any(not (row[0] and any(row[1:-1])) and
                         all((not request[i] or row[i]) and
                             (not forbid[i] or not row[i]) for i in range(k))
                         for row in product((False, True), repeat=k))
            branches = (not any(p == 3 for p in pins) and
                        (not request[0] or not any(request[1:-1])))
            assert branches == direct
            count += 1
    print(count, "column projections")


def check(r):
    types = [frozenset(p) for p in combinations(range(7), 2)]
    h = [(p, i) for p in types for i in range(r)]
    n = len(h)
    adj = {x: {y for y in h if not x[0] & y[0]} for x in h}
    blocks = {(x, p): {y for y in h if y[0] == p and y != x}
              for x in h for p in types if p & x[0]}
    q = n*len(blocks)
    assert 2*q+n < 2*(q+2)+(q+2)//2+1
    for (x, p), y in blocks.items():
        assert len(y)+1 >= r and x not in y and not adj[x] & y
        assert all(not adj[w] & y for w in y)
    for x, y in combinations(h, 2):
        if y not in adj[x]:
            assert y in blocks[x, y[0]]
    # All oriented top core edges and all possible erased-edge tips.
    witnesses = 0
    for a in h:
        symbols = sorted(set(range(7))-a[0])
        rim = [frozenset((symbols[i], symbols[j])) for i, j in
               [(0, 1), (2, 3), (0, 4), (1, 2), (3, 4)]]
        for b in adj[a]:
            common = adj[a] & adj[b]
            assert len(common) == 3*r
            for v in common:
                w = {a, b, v}
                pentagon = [next(x for x in adj[a]-w if x[0] == p) for p in rim]
                for d, e in zip(pentagon, pentagon[1:]+pentagon[:1]):
                    assert e in adj[d] and (adj[d] & adj[e])-w
                witnesses += 1

    # All ordered edges are equivalent by symbol and copy permutations.
    # Compress a complete bipartite block to the larger available side.
    a = h[0]
    b = next(iter(adj[a]))
    moved = {a: b, b: a}
    def loss(s, repair):
        cost = 0
        for (x, _), y in blocks.items():
            new = moved.get(x, x) if repair else x
            available_u = (n-1)*int(x not in s) + int(new not in s)
            available_v = n*int(not y & s)
            cost += n-max(available_u, available_v)
        return cost

    triples = [set(t) for t in combinations(h, 3)
               if all(j in adj[i] for i, j in combinations(t, 2))]
    for s in triples:
        assert not set.intersection(*(adj[i] for i in s))
        # A clique can never touch both attachments of one block.
        if len(s & {a, b}) == 1:
            assert loss(s, True) >= 1
        if {a, b} <= s:
            assert loss(s, False) == 0
    for x, y in combinations(h, 2):
        if y not in adj[x]:
            assert loss({x, y}, True) >= n-1
    print(r, "copies,", witnesses, "ordered witnesses,", len(triples),
          "core triangles,", len(blocks), "blocks")


if __name__ == "__main__":
    elimination()
    check(2)
    check(3)
