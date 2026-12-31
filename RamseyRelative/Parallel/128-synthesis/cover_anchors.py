"""Regression checks for CoverAnchors.md. No Ramsey table needed."""
from functools import lru_cache
from itertools import combinations
from cut_rewiring import edge, powers, conflicts, safe


def alpha(vertices, edges):
    @lru_cache(None)
    def solve(s):
        if not s:
            return 0
        v = max(s, key=lambda x: len(adj[x] & s))
        rest = s - {v}
        return max(solve(rest), 1 + solve(rest - adj[v]))
    adj = {x: set() for x in vertices}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return solve(frozenset(vertices))


def check(host, g, groups, x, f, anchors, extra, prices, expected):
    # Auxiliary vertices are negative. All controls have triangle-free hosts.
    assert conflicts(host, g) == g
    t = len(groups)
    union = set().union(*groups)
    assert sum(map(len, groups)) == len(union) and x <= union <= host
    aux = set().union(*f)
    assert conflicts(aux, f) == f and not aux & host
    assert len(set(anchors)) == t and set(anchors) <= aux
    assert not any(e <= set(anchors) for e in f)
    beta = alpha(aux, f)
    tail = aux - set(anchors)
    rows = {v: set().union(*(groups[i] for i, a in enumerate(anchors)
                              if edge(v, a) in f)) for v in tail}
    needed = {e for e in g if any(e <= r for r in rows.values())}
    assert all(e & x for e in needed)
    for v in extra:
        rows[v] = union
    assert all(not e <= r-x for e in g for r in rows.values())

    def price(drop):
        return alpha(host-drop, {e for e in g if not e & drop})

    def q(drop):
        return max(price(drop | set().union(*(groups[i] for i in l)))
                   - t + len(l) for l in powers(range(t)))

    p, r = price(set()), price(union)
    assert (p, q(set()), q(x), r) == prices
    if extra:
        assert len(extra) == q(x) - r
    out = (host-x) | tail | extra
    edges = ({e for e in g if not e & x} | {e for e in f if e <= tail}
             | {edge(v, u) for v, row in rows.items() for u in row-x})
    assert conflicts(out, edges) == edges
    a = alpha(out, edges)
    assert a <= beta + q(x)
    assert (len(out), a) == expected
    print("Host prices", prices, "output order and rank", expected)
    return needed


def main():
    cycle = {edge(-i-1, -((i+1) % 5) - 1) for i in range(5)}
    host = set(range(20))
    g = {edge(i, j) for i, j in combinations(host, 2)
         if i//10 == j//10 and (i-j) % 5 in (1, 4)}
    module = safe(set(range(10)), {e for e in g if max(e) < 10})
    assert all(any(len(u) == 4 and not u & v for u in module) for v in module)
    check(host, g, [{5, 6, 7}, {15, 16, 17}], {6, 16}, cycle,
          [-1, -3], set(), (8, 6, 6, 6), (21, 8))
    # No tail vertex sees both anchors. Keep an edge between groups.
    f = {edge(-1, -2), edge(-3, -4)}
    assert not check(set(range(4)), {edge(1, 2)}, [{0, 1}, {2, 3}],
                     set(), f, [-1, -3], set(), (3, 1, 1, 0), (6, 3))
    # Internal cover reduces q. Extra full-row vertex spends slack.
    check(set(range(4)), {edge(0, 1), edge(1, 2)}, [{0, 1, 2, 3}],
          {0, 2}, {edge(-1, -2)}, [-1], {4}, (3, 2, 1, 0), (4, 2))


if __name__ == "__main__":
    main()
