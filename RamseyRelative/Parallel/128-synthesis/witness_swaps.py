"""Lightweight checks for WitnessSwaps.md. Run with assertions enabled."""
from itertools import permutations, product
from cut_rewiring import powers, edge, conflicts
from simultaneous_arrivals import check_base, suppress, maximum_matching


def largest(neighbours, f, blocked):
    """Remove vertices reaching a terminal or blocked request."""
    image = set(f.values())
    bad = set(blocked) | {x for x, ns in neighbours.items() if ns - image}
    while True:
        nxt = bad | {x for x, ns in neighbours.items()
                     if any(f[y] in ns for y in bad)}
        if nxt == bad:
            return set(f) - bad
        bad = nxt


def check_closure():
    requests = set(range(3))
    top = set(range(4))
    count = 0
    for rows in product(powers(top)[1:], repeat=len(requests)):
        neighbours = dict(enumerate(rows))
        tight = [p for p in powers(requests)
                 if len(set().union(*(rows[x] for x in p))) == len(p)]
        for assignment in permutations(top, len(requests)):
            if not all(t in rows[x] for x, t in enumerate(assignment)):
                continue
            f = dict(enumerate(assignment))
            for blocked in powers(requests):
                expected = set().union(*(p for p in tight if not p & blocked))
                assert expected in tight
                assert largest(neighbours, f, blocked) == expected
                count += 1
    print(count, "closure comparisons against direct tight subsets")


def check_swap(copies):
    v, g, w = check_base()
    domain, available = suppress(v, g, w, set(), 0)
    pairing = set(maximum_matching(domain, available))
    requests, f = set(), {}
    for i in range(copies):
        a = 17 + 8*i
        v = v | set(range(a, a+8))
        g = g | {edge(a+x, a+(x+j)%8) for x in range(8) for j in (1, 4)}
        g |= {edge(a+x, y) for x in (3, 6) for y in (6, 8)}
        w = w | {a, a+2, a+5}
        requests |= {a+3, a+6}
        f.update({a+3: a+2, a+6: a+5})
        pairing |= {edge(a+x, a+y) for x, y in [(0,7), (3,4), (6,5), (1,2)]}
    bad = conflicts(v, g)
    erased = conflicts(v, g-{edge(0,1)})
    assert not any(c <= w for c in erased)
    assert not any(c <= requests | {0} for c in bad)
    rows = {x: {t for t in w-{0} if edge(x,t) in g} for x in requests}
    assert all(f[x] in rows[x] for x in requests)
    assert largest(rows, f, set()) == requests
    changed = (w-set(f.values())) | requests
    assert len(changed) == len(w) and not any(c <= changed for c in erased)
    assert not any(c <= changed-{0} for c in bad)
    domain, available = suppress(v, g, changed, set(), 0)
    assert pairing <= available and set().union(*pairing) == domain
    assert 2*len(pairing) == len(domain)
    print(len(requests), "requests absorbed in one literal witness")


if __name__ == "__main__":
    check_closure()
    check_swap(1)
    check_swap(4)
