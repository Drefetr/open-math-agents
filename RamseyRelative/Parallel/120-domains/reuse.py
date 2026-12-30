"""Local tests for Reuse.md. No first-failure or Ramsey-order claim."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions")


def subsets(vertices):
    for size in range(len(vertices)+1):
        for part in combinations(sorted(vertices), size):
            yield set(part)


def solutions(edges, vertices):
    for row in subsets(vertices):
        if all(not ({a, b} <= row) if sign else bool({a, b} & row)
               for (a, b), sign in edges.items()):
            yield row


def tops(vertices, edges):
    rows = [s for s in subsets(vertices) if all(not set(e) <= s for e in edges)]
    best = max(map(len, rows))
    return [s for s in rows if len(s) == best]


def exchange(a, b, edges):
    unseen = a ^ b
    parts = []
    while unseen:
        component = {min(unseen)}
        while True:
            larger = component.copy()
            for pair in edges:
                if component & set(pair):
                    larger.update(set(pair) & unseen)
            if larger == component:
                break
            component = larger
        assert len(a & component) == len(b & component)
        parts.append((a & component, b & component))
        unseen -= component
    return [(a & b).union(*picks) for picks in product(*parts)]


def check():
    # Two pentagons at t. Positive edge = forbid choosing both ends.
    plus = {'ai', 'jb', 'tk', 'mn', 'ot'}
    minus = {'ta', 'ij', 'bt', 'km', 'no'}
    edges = {e: e in plus for e in plus | minus}
    vertices = set('tabijkmno')
    assert not any(all(''.join(p) in edges or ''.join(p[::-1]) in edges
                       for p in combinations(tri, 2)) for tri in combinations(vertices, 3))
    assert not list(solutions(edges, vertices))
    for e, sign in edges.items():
        assert list(solutions({f: s for f, s in edges.items() if f != e}, vertices))
        assert any(len(set(e+f+g)) == 6 for f, g in combinations(
            [h for h in edges if edges[h] == sign], 2))
    old = dict(edges, ta=True, bt=True)
    assert any(not row & set('tab') for row in solutions(old, vertices))
    rest = {e: s for e, s in edges.items() if e not in {'ta', 'bt'}}
    rows = list(solutions(rest, vertices))
    assert all('t' not in row and not set('ab') <= row for row in rows)
    assert all(any(v in row for row in rows) for v in 'ab')
    for walk in ('tkmnot', 'aijb'):
        for n, (a, b) in enumerate(zip(walk, walk[1:])):
            assert rest[a+b] == (n % 2 == 0)
    print("minimal link", len(edges), "constraints, both pins, both walks")
    # Leaves keep t in the maximum sets of this local positive graph.
    f = plus | {'kK', 'oO'}
    maximum = tops(vertices | set('KO'), f)
    # Use one end of each of ai, jb and mn.
    a = set('tajmKO')
    b = set('tibnKO')
    assert a in maximum and b in maximum
    mixed = exchange(a, b, f)
    assert all(s in maximum for s in mixed)
    joint = sum(set('tab') <= s for s in mixed)
    assert joint > 0
    print("local exchanges", len(mixed), "containing both pins", joint)


if __name__ == "__main__":
    check()
