"""Checks for PoolOrder.md. Run with assertions enabled."""
from fractions import Fraction
from itertools import combinations
from cut_rewiring import edge, safe, conflicts


def prices():
    # Monotone integer profiles. Check the conversion of the minimum
    # competitor count to a common slack on a shorter interval.
    from itertools import combinations_with_replacement
    count = 0
    for r in range(1, 8):
        for p in combinations_with_replacement(range(r+1), r+1):
            if p[0] >= r or any(x < i for i, x in enumerate(p)):
                continue
            ell = min(j-max(q for q in range(j+1) if p[q] < j)
                      for j in range(p[0]+1, r+1))
            d = ell-1
            assert all(p[q] >= q+d for q in range(r-d+1))
            count += 1
    print("Eligible price profiles:", count)


def installation(stars):
    # Two labels reserved in C5. In the star case each centre has
    # two half-loaded edges and a shared external supporting point.
    v = {0, 1}
    g = set()
    groups = [{0}, {1}]
    w = {0: 1, 1: 1}
    if stars:
        v.add(6)
        for i in range(2):
            for y in (2+2*i, 3+2*i):
                groups[i].add(y)
                v.add(y)
                w[y] = Fraction(1, 2)
                g.update((edge(i, y), edge(i, 6), edge(y, 6)))
    old = safe(v, g)
    assert frozenset().union(*groups) in old
    cap = max(len(u)+sum(w.get(x, 0) for x in v-u) for u in old)
    h = g | {edge(8, 9)}
    for z, row in ((7, groups[0] | groups[1]), (8, groups[0]), (9, groups[1])):
        h.update(edge(z, x) for x in row)
    out = v | {7, 8, 9}
    assert conflicts(v, g) <= conflicts(out, h)
    assert not any(all(edge(a, b) in h for a, b in combinations(t, 2))
                   for t in combinations(out, 4))
    for u in safe(out, h):
        assert len(u-v) <= sum(w.get(x, 0) for x in v-u)
        assert len(u) <= cap


def base():
    # All feasible counts, including bases partly deleted.
    for c in range(1, 16):
        for d in range(1, c+1):
            w = min(Fraction(1, 2), Fraction(d, c))
            for t in range(c+1):
                for hits in range(c-t+1):
                    if t >= min(d, c-t-hits):
                        assert w*(c-hits) <= t
                        if 4*t < d:
                            assert 4*w*hits >= d


if __name__ == "__main__":
    prices()
    installation(False)
    installation(True)
    base()
    print("Independent and loaded-star Ramsey installations, partial base and omission prices passed.")
