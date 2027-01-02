"""Test combined cap, order, collision and newly bare hub starts."""
from all_link_types import cap, ring
from shared_relay_loss import edge, forbidden, induced


def build(a, r):
    g = {}
    rim = ring(g, 'r', 5, ['h'])
    edge(g, rim[1], 'z')
    for j in range(r):
        edge(g, 'z', ('i', j))
    rows = []
    for side in range(2):
        leaves = {(side, j) for j in range(a+1)}
        for v in leaves:
            edge(g, ('s', side), v)
        rows.append(leaves | {'z'})
    return g, rim, rows


def check(a, r):
    g, rim, rows = build(a, r)
    c = cap(g)
    assert c == 5+r+2*(a+1)
    for row in rows:
        assert all(not g[v] & row for v in row)
        assert c-cap(induced(g, row)) == a
    assert rows[0] & rows[1] == {'z'}
    # First delete the shared point. The centres become isolated.
    base = induced(g, {'z'})
    for ordered in (False, True):
        out = base
        if ordered:
            out = induced(base, {'h'} | {('i', j) for j in range(r)})
            for j in range(r):
                for t in (1, 4):
                    edge(out, ('a', j), rim[t])
                for t in (2, 3):
                    edge(out, ('b', j), rim[t])
                for i in range(j):
                    edge(out, ('a', i), ('b', j))
        assert cap(out) == c - 2*ordered
        change = (r-1 if ordered else 0)-1
        assert len(out)-len(g) == change
        out = induced(out, set())
        for j in range(a):
            for side, row in enumerate(rows):
                for v in row-{'z'}:
                    edge(out, ('v', side, j), v)
            for i in range(a):
                edge(out, ('v', 0, j), ('v', 1, i))
        assert cap(out) == c - 2*ordered and len(out)-len(g) == change+2*a


def isolate():
    g = {}
    rim = ring(g, 'r', 5, ['h'])
    b = induced(g, {rim[1], rim[4]})
    pin = frozenset(('h', rim[0]))
    assert pin in forbidden(b) and pin not in forbidden(g)
    # Omitting the old H point lets both copies coexist with it.
    out = induced(b, {'h'})
    out['a'] = set()
    for t in (2, 3):
        edge(out, 'b', rim[t])
    test = {'a', 'b', rim[0]}
    assert not any(e <= test for e in forbidden(out))
    edge(out, 'a', rim[0])
    assert any(e <= test for e in forbidden(out))


if __name__ == '__main__':
    for a, r in [(1, 3), (2, 4), (4, 5)]:
        check(a, r)
    isolate()
    print('Shared deletion, both gains, combined caps and newly bare pin passed.')
