"""Finite checks for SplitNeighbourhoods.md. Run with assertions enabled."""
from fractions import Fraction
from itertools import combinations, product
from math import prod
from cut_rewiring import conflicts, edge, powers, safe


def install(v, e, rows, colours, links):
    sites = tuple(range(len(v), len(v)+len(colours)))
    extra = {edge(i, x) for i, c in zip(sites, colours) for x in rows[c]}
    new = {edge(sites[i], sites[j]) for i, j in links}
    out = v | set(sites)
    edges = e | extra | new
    assert not any(all(edge(*p) in edges for p in combinations(t, 2))
                   for t in combinations(out, 4))
    assert conflicts(v, e) | new <= conflicts(out, edges)
    return out, edges


def control(d, marked):
    a = set(range((4 if marked else 2)*d))
    b = set(range(len(a), len(a)+d))
    e = {edge(x, y) for x in a for y in b}
    if marked:
        e.update(edge(i, i+1) for i in range(0, len(a), 2))
    choices = safe(a | b, e)
    assert a in choices and max(map(len, choices)) == len(a)
    assert max(len(s) for s in choices if s & b) == len(a)-d
    assert any(b <= s and len(s) == len(a)-d for s in choices)
    row = set(range(len(a)//2))
    v, f = install(a | b, e, [row, a-row], [0]*d+[1]*d,
                   product(range(d), range(d, 2*d)))
    assert max(map(len, safe(v, f))) == len(a)
    old = v-{max(v)}
    assert max(map(len, safe(old, {p for p in f if p <= old}))) == len(a)


def experiment(v, e, centres, b):
    bad = conflicts(v, e)
    choices = safe(v, e)
    cap = max(map(len, choices))
    near = [s for s in choices if cap-len(s) < b]
    links = [{y for y in v if edge(x, y) in e} for x in centres]
    owners = {y: [i for i, link in enumerate(links) if y in link]
              for y in set.union(*links)}
    records = []
    for i, x in enumerate(centres):
        slack = cap-max(len(s) for s in choices if x in s)
        assert slack >= b
        private = {y for y in links[i] if len(owners[y]) == 1}
        families = set()
        for s in near:
            obs = {z-{x}-private for z in bad if x in z and z-{x} <= s}
            if frozenset() in obs:
                continue
            obs = frozenset(t for t in obs if not any(u < t for u in obs))
            tau = min(len(t) for t in powers(set().union(*obs))
                      if all(t & z for z in obs))
            assert tau >= slack-(cap-len(s))+1
            families.add(obs)
        def below(f, g):
            return all(any(z <= t for z in g) for t in f)
        records.append([f for f in families if not any(
            g != f and below(g, f) for g in families)])
    def price(f):
        return min(prod(1-Fraction(1, prod(len(owners[y]) for y in t)) for t in m)
                   for m in powers(f) if sum(map(len, m)) == len(set().union(*m)))
    bounds = [min(1, sum(map(price, fs))) for fs in records]
    misses = [0]*len(centres)
    n = 0
    for assignment in product(*owners.values()):
        n += 1
        rows = [set() for _ in centres]
        for y, i in zip(owners, assignment):
            rows[i].add(y)
        good = []
        for i, row in enumerate(rows):
            out = v | {len(v)}
            edges = e | {edge(y, len(v)) for y in row}
            new = conflicts(out, edges)-bad
            blocked = all(any(z <= (s | {len(v)}) for z in new) for s in near)
            if all(any(z <= row for z in f) for f in records[i]):
                assert blocked
            if blocked:
                good.append(i)
            else:
                misses[i] += 1
        if len(good) >= 2:
            out, edges = install(v, e, rows, good[:2], [(0, 1)])
            assert max(map(len, safe(out, edges))) == cap
    assert all(Fraction(t, n) <= u for t, u in zip(misses, bounds))
    return n


if __name__ == "__main__":
    for d in (1, 2):
        for marked in (False, True):
            control(d, marked)
    # Nonadjacent centres with private and shared contacts.
    v = set(range(8))
    e = {edge(x, y) for x in (0, 1) for y in range(2+x, 7+x)}
    count = 0
    for extra in (set(), {edge(3, 4)}, {edge(3, 4), edge(5, 6)}):
        for centres in ((0, 1), (0, 0), (0, 1, 0)):
            for b in (1, 2):
                count += experiment(v, e | extra, centres, b)
    print("Four recovery controls and", count, "ownership assignments passed.")
