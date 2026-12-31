"""Exact probability checks for WeightedPatterns.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from cut_rewiring import conflicts, edge, powers
from shared_history import step


def check(s, r):
    x = set(range(4))
    g = {edge(0, 1), edge(1, 2), edge(2, 3)}
    demands = [{4, 5}, {4, 5}, {4, 6}, {7, 8}]
    t = set(range(4, 9))
    # Vertices 9 and 10 force the first two marked requests by triangles.
    for i, request in enumerate(demands):
        g.update(edge(i, v) for v in request)
    for i, v in enumerate((4, 5)):
        t.add(9+i)
        g.add(edge(v, 9+i))
        g.add(edge(i, 9+i))
    bad = conflicts(x | t, g)
    safe = lambda a: not any(e <= a for e in bad)
    assert safe(t) and all(safe((t-demands[i]) | {i}) for i in x)
    assert all(safe({y for y in x | t if edge(i, y) in g}) for i in x | t)
    cap = max(len(a) for a in powers(x | t) if safe(a))
    active = [{i for i in x if v in demands[i] and edge(i, v) not in bad}
              for v in sorted(t)]
    k, b = 2, 2
    assert max(sum(i in a for a in active) for i in x) == k
    law = Counter({((F(1),)*len(x), ()): F(1)})
    for a in active:
        if not a:
            continue
        new = Counter()
        for state, p in law.items():
            for out, z in step(state, a, a, g, k, s, F(3, 4)).items():
                new[out] += p*z
        law = new
    gamma = 1/max(max(w) for w, h in law)
    e0 = {e for e in g if e <= x}
    moments = {e: sum(p*prod(w[i] for i in e) for (w, h), p in law.items())
               for e in e0}
    assert moments[edge(2, 3)] == 1
    # Integrate conditional independent sampling before colouring.
    samples = Counter()
    for (w, h), p in law.items():
        for u in powers(x):
            samples[u] += p*prod(gamma*w[i] if i in u else 1-gamma*w[i] for i in x)
    assert sum(samples.values()) == 1
    rho = F(1, r**(b-1))
    occ = F(0)
    both = Counter()
    for colours in product(range(r), repeat=5):
        bins = [{i for i in x if all(colours[v-4] == j for v in demands[i])}
                for j in range(r)]
        for j, group in enumerate(bins):
            keep = t-{4+i for i, c in enumerate(colours) if c == j}
            for u in powers(group):
                if not any(e <= u for e in e0):
                    assert safe(keep | u) and len(u) <= cap-len(keep)
            for u, p in samples.items():
                mass = p/r**5
                occ += mass*len(u & group)
                for e in e0:
                    if e <= u & group:
                        both[e] += mass
    assert occ == gamma*rho*len(x)
    for e in e0:
        i, j = e
        overlap = len(demands[i] & demands[j])
        assert both[e] == gamma**2*rho**2/r*r**overlap*moments[e]
    return moments[edge(0, 1)]


if __name__ == '__main__':
    seen = {check(s, r) for s, r in product((1, 3, 12), (2, 3))}
    assert 0 in seen and max(seen) > 0
    print("Exact bin and weight moments passed", sorted(seen))
