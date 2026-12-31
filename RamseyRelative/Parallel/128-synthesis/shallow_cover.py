"""Lightweight checks for ShallowCover.md."""
from fractions import Fraction
from itertools import combinations, product


def subsets(s):
    for n in range(len(s)+1):
        for x in combinations(s, n):
            yield frozenset(x)


def install(repeat):
    # Four paths. Either two incompatible groups, or one group using
    # the same two double-price requests in both copies of C5.
    paths = [(4*i, 4*i+1, 4*i+2, 4*i+3) for i in range(4)]
    edges = {tuple(sorted(e)) for p in paths for e in zip(p, p[1:])}
    if not repeat:
        edges.update((paths[i][0], paths[j][3])
                     for i in (0, 1) for j in (2, 3))
    rows = [{a, d} for a, b, c, d in paths]
    if repeat:
        rows = [rows[0] | rows[1], rows[2] | rows[3]]
    old = list(range(16))
    new = list(range(16, 22))
    out = edges.copy()
    for g in range(2):
        x, y, z = new[3*g:3*g+3]
        l, r = rows if repeat else rows[2*g:2*g+2]
        # C5 with independent labels at 0,2. Nonlabels 1,3,4.
        out.add((y, z))
        for site, row in ((x, l | r), (y, r), (z, l)):
            out.update((v, site) for v in row)
    assert not any(all(e in out for e in combinations(triple, 2))
                   for triple in combinations(old + new, 3))

    def free(s, graph):
        return not any(a in s and b in s for a, b in graph)

    costs = dict.fromkeys(subsets(range(len(rows))), 99)
    for u in subsets(old):
        if not free(u, edges):
            continue
        answers = [i for i, row in enumerate(rows) if u.isdisjoint(row)]
        for j in subsets(answers):
            costs[j] = min(costs[j], 8-len(u))
        for sites in subsets(new):
            if free(sites | u, out):
                assert len(sites) <= len(answers) * (1+repeat) <= 8-len(u)
    assert all(costs[j] == len(j)*(1+repeat) for j in costs)


def fractional():
    # Three possible pairs of requests, half a unit per pair,
    # with additional singleton mass to cover larger prices.
    for p in product(range(1, 4), repeat=3):
        cover = {j: Fraction(1, 2) for j in combinations(range(3), 2)}
        cover.update({(i,): n-1 for i, n in enumerate(p)})
        xi = sum(cover.values())
        unit = [Fraction(i+1, 3) for i in range(3)]
        rem = list(p)
        while any(rem):
            weight = sum(u*n for u, n in zip(unit, rem))
            values = {j: sum(unit[i] for i in j if rem[i]) for j in cover}
            assert sum(cover[j]*v for j, v in values.items()) >= weight
            j = max(values, key=values.get)
            assert xi*values[j] >= weight
            for i in j:
                rem[i] = max(0, rem[i]-1)


if __name__ == "__main__":
    install(False)
    install(True)
    fractional()
    print("Incompatible groups, repeated rows and fractional grouping passed.")
