"""Independent integer rank audit for Rank.md. Run with Python 3.10+."""

from itertools import combinations


PHI = {
    5: (-5, -6, -5, -4, -3, 0),
    6: (-4, -4, -3, -1, 0, 3, 0),
    7: (-1, -1, 1, 3, 5, 8, 6, 0),
}
OMEGA = {
    5: (-35, -42, -35, -24, -12, 0),
    6: (-28, -28, -21, -10, 2, 12, 0),
    7: (-7, -7, 7, 18, 28, 38, 24, 0),
}


STAR = {
    5: (-40, -48, -40, -26, -13, 0),
    6: (-32, -32, -24, -10, 3, 13, 0),
    7: (-8, -8, 8, 22, 32, 42, 26, 0),
}
SELECTIVE = {
    5: (-160, -192, -160, -80, -40, 0),
    6: (-128, -128, -96, -28, 12, 40, 0),
    7: (-32, -32, 32, 88, 128, 168, 80, 0),
}

# Attained tuples (j, phi, C, C_0) used to prove optimality at the local level.
WITNESSES = {
    5: {(5, 0, 0, 0)},
    6: {(4, -1, 3, 0), (5, 3, -3, -3)},
    7: {(3, 0, 6, 0), (4, 4, 0, 0), (5, 8, -6, 0)},
}


def links(h):
    """Branch on all edges. Only discard triangles, isolates and unsorted degrees."""
    pairs = list(combinations(range(h), 2))
    masks = [0] * h

    def visit(index):
        if index == len(pairs):
            degrees = [m.bit_count() for m in masks]
            if degrees[0] > 0 and degrees == sorted(degrees):
                yield tuple(masks)
            return
        u, v = pairs[index]
        yield from visit(index + 1)
        if masks[u] & masks[v] == 0:
            masks[u] |= 1 << v
            masks[v] |= 1 << u
            yield from visit(index + 1)
            masks[u] ^= 1 << v
            masks[v] ^= 1 << u

    yield from visit(0)


def rank(h, constraints):
    """Fraction-free elimination on rows e_u + sign*e_v."""
    basis = {}
    for u, v, sign in constraints:
        row = [0] * h
        row[u], row[v] = 1, sign
        for index in range(h):
            if not row[index]:
                continue
            if index not in basis:
                basis[index] = row
                break
            other = basis[index]
            row = [other[index] * x - row[index] * y for x, y in zip(row, other)]
    return len(basis)


def audit(h):
    phi = [-100] * (h + 1)
    omega = [-1000] * (h + 1)
    star = [-1000] * (h + 1)
    selective = [-1000] * (h + 1)
    seen = set()
    count = 0
    for link in links(h):
        edges = [(u, v, 1) for u, v in combinations(range(h), 2) if link[u] >> v & 1]
        if any(all((m >> u ^ m >> v) & 1 for u, v, _ in edges) for m in range(1 << h)):
            continue  # bipartite
        count += 1
        for mask in range(1 << h):
            j = mask.bit_count()
            inside = [y for y in range(h) if not mask >> y & 1]
            single = [(u, v, s) for u, v, s in edges if mask >> u & 1 and mask >> v & 1]
            differences = []
            special = []
            p1 = 0
            for y in inside:
                common = [x for x in range(h) if (link[y] & mask) >> x & 1]
                p1 += len(common)
                rows = [(common[0], x, -1) for x in common[1:]]
                differences.extend(rows)
                if not (link[y] & ~mask):
                    special.extend(rows)
            p0 = len(edges) - p1 - len(single)
            first = rank(h, single)
            change = 2 * (rank(h, single + differences) - first) - len(differences)
            subchange = 2 * (rank(h, single + special) - first) - len(special)
            value = 2 * p0 + 3 * p1 - 3 * len(inside) - 6 * (j - first)
            seen.add((j, value, 3 * change, 3 * subchange))
            combined = 7 * value + 9 * change
            optimum = 8 * value + 11 * change
            adjusted = 4 * optimum + 12 * subchange
            star[j] = max(star[j], optimum)
            selective[j] = max(selective[j], adjusted)
            phi[j] = max(phi[j], value)
            omega[j] = max(omega[j], combined)
    assert tuple(phi) == PHI[h]
    assert tuple(omega) == OMEGA[h]
    assert tuple(star) == STAR[h]
    assert tuple(selective) == SELECTIVE[h]
    assert seen >= WITNESSES[h]
    cost = {5: 5, 6: 4, 7: 1}[h]
    for j, value in enumerate(omega):
        assert value <= -7 * cost + (h + 2) * j
        assert star[j] <= -8 * cost + (h + 3) * j
        assert selective[j] <= -32 * cost + {5: 32, 6: 35, 7: 40}[h] * j
    print(f"h={h} links={count} assignments={count * (1 << h)}")
    print("phi  ", *phi)
    print("omega", *omega)
    print("star ", *star)
    print("prime", *selective)


def large_links(h):
    """Relax links of order 8 and 9 to counts, using the cases in Rank.md."""
    limit = (h - 1) ** 2 // 4 + 1
    for j in range(h + 1):
        m = h - j
        for outside in range(j * j // 4 + 1):
            for inside in range(m * m // 4 + 1):
                for cross in range(min(j * m, j * (h - 3), limit - outside - inside) + 1):
                    if j == 2 and outside == 1 and cross >= m:
                        continue
                    for lam in range(max(j - outside, int(1 <= j <= 4)), j + 1):
                        for mu in range(lam + 1):
                            if (j == 1 or j == 2 or (j == 3 and lam == 1)) and mu == 0:
                                continue
                            # Larger z lowers the score at fixed ranks.
                            z = max(lam - mu, cross - m)
                            phi = 2 * inside + 3 * cross - 3 * m - 6 * lam
                            yield 8 * phi - 11 * z + 22 * (lam - mu) - 10 * j


def defect_audit():
    charges = [max(v - 10 * j for j, v in enumerate(STAR[h])) for h in (5, 6, 7)]
    charges += [max(large_links(h)) for h in (8, 9)]
    charges += [10 * h for h in range(10, 14)]
    assert charges == [-40, -32, -8, 24, 72, 100, 110, 120, 130]
    costs = [max(charges[:3 + delta]) for delta in range(1, 7)]
    assert costs == [24, 72, 100, 110, 120, 130]
    states = {0: 0}
    tested = 0
    for r in range(13):  # H >= 33, a >= 22
        assert sorted(states) == list(range(r, 6 * r + 1))
        for total, score in states.items():
            assert score == min(48 * total - 24 * r, 28 * total + 16 * r, 10 * total + 70 * r)
        tested += len(states)
        following = {}
        for total, score in states.items():
            for delta, charge in enumerate(costs, 1):
                following[total + delta] = max(following.get(total + delta, -1), score + charge)
        states = following
    print("verified (r, defect) pairs", tested)
    print("g(5..13)", *charges)
    print("cost(1..6)", *costs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for degree in (5, 6, 7):
        audit(degree)
    defect_audit()

    # Independent count-vector test of the adaptive recurrence.
    from itertools import combinations_with_replacement
    costs = (0, 24, 68, 96, 110, 120, 130)
    for r in range(13):
        values = {}
        for ds in combinations_with_replacement(range(1, 7), r):
            d = sum(ds)
            values[d] = max(values.get(d, 0), sum(costs[i] for i in ds))
        for d in range(r, 6 * r + 1):
            assert values[d] == min(44*d-20*r, 28*d+12*r, 14*d+54*r, 10*d+70*r)
    print("Adaptive defect envelope verified")
