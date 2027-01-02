"""Tests for simultaneous price transfers, with original and rebuilt tips."""
from shared_relay_loss import edge, induced, bare_rank, forbidden, subsets, safe


def chains(a, m, template, labels):
    g = {}
    rows = [set() for _ in range(m)]
    for r in range(a):
        leaf = (r, -1)
        rows[0].add(leaf)
        edge(g, leaf, (r, 0))
        for v in range(2*m+1):
            edge(g, (r, v), (r, (v+1) % (2*m+1)))
        for j in range(1, m):
            rows[j].add((r, 2*j-1))
    cap = a*(m+1)
    assert bare_rank(g) == cap
    assert bare_rank(induced(g, set.union(*rows[1:]))) == cap
    assert bare_rank(induced(g, rows[0])) == cap-a
    for r in range(a):
        for v in range(2, 2*m, 2):
            edge(g, (r, -1), (r, v))
    assert bare_rank(g) == cap
    for row in rows:
        assert bare_rank(induced(g, row)) == cap-a
    assert bare_rank(template) <= a
    before = len(g)
    for v in template:
        for i in rows[labels[v]]:
            edge(g, (-1, v), i)
        for w in template[v]:
            edge(g, (-1, v), (-1, w))
    assert len(g) == before+len(template) and bare_rank(g) == cap


def rank(g):
    f = forbidden(g)
    return max(len(s) for s in subsets(g) if safe(f, s))


def marked():
    g = {}
    # h tests the row ij. Old paths i-w-q and j-v-p prevent
    # clearing both bare neighbours of x from just one endpoint.
    for e in ("hi", "hj", "ij", "xp", "xq", "iw", "wq", "jv", "vp"):
        edge(g, *e)
    assert rank(g) == 4
    assert safe(forbidden(g), set("ijpq"))
    assert g["i"] & g["q"] and g["j"] & g["p"]
    plus = induced(g, set())
    edge(plus, "i", "p")
    edge(plus, "j", "q")
    assert forbidden(plus) == forbidden(g) | {frozenset("ip"), frozenset("jq")}
    assert not any(safe(forbidden(plus), s) and len(s) == 4
                   for s in subsets(set(g)-set("hx")))
    # Reuse h as the original site.
    edge(plus, "h", "z")
    edge(plus, "z", "x")
    assert len(plus) == len(g)+1 and rank(plus) <= 4


if __name__ == "__main__":
    edge_template = {0: {1}, 1: {0}}
    pentagon = {i: {(i-1) % 5, (i+1) % 5} for i in range(5)}
    for m in (2, 4, 11):
        chains(1, m, edge_template, [0, 1])
    chains(2, 3, pentagon, [0, 1, 0, 1, 2])
    chains(2, 5, pentagon, list(range(5)))
    marked()
    print("Simultaneous transfers, repeated colours and marked clearing passed.")
