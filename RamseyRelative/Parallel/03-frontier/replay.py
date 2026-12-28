"""Compare the frontier tests and all flips to the independent site test.
Python 3.10+, standard library, assertions enabled. Abstract one-sign inputs.
"""
from itertools import product

# Each input gives order, edges, A, A'. Labels run from 0 through n-1.
CASES = {
    "pin": (8, [(0, 1), (1, 2), (2, 3), (0, 4), (2, 7),
                (3, 4), (3, 5), (3, 6), (4, 7)], [4, 5], [6, 7]),
    "empty": (8, [(0, 1), (1, 2), (2, 3), (3, 5), (3, 6), (0, 6), (4, 6),
                  (1, 4), (0, 5), (4, 5)], [4, 7], [5, 6, 7]),
    "extend": (9, [(0, 1), (1, 2), (2, 3), (0, 4), (3, 5), (2, 6), (5, 8),
                   (0, 8), (1, 7), (6, 8), (3, 4), (5, 7)],
               [4, 5, 6], [4, 7, 8]),
    "open": (7, [(0, 1), (1, 2), (0, 3), (2, 6), (3, 6)], [3, 4], [5, 6]),
    "split": (8, [(1, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 6), (4, 7)],
              [3, 4, 5], [5, 6, 7]),
    "swap": (9, [(1, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 6), (4, 7),
                 (1, 8), (0, 8), (5, 8), (2, 3)], [3, 4, 5], [5, 6, 7]),
    "path5": (12, [(0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (7, 8), (9, 10),
                   (2, 5), (0, 6), (4, 6), (0, 7), (3, 7), (1, 8), (4, 8),
                   (1, 9), (3, 9), (0, 10), (2, 10), (4, 10)],
              [5, 7, 9, 11], [6, 8, 10, 11]),
}
EDGES = [(0, 1), (1, 2), (0, 4), (2, 4), (1, 6),
         (3, 4), (4, 5), (5, 6), (6, 3)]
SITES = [tuple(i for i in range(7) if s >> i & 1) for s in range(128)
         if all(not (s >> i & 1 and s >> j & 1) for i, j in EDGES)]


def mask(labels):
    return sum(1 << i for i in labels)


def subsets(s):
    r = s
    while True:
        yield r
        if not r:
            return
        r = (r - 1) & s


def points(s):
    while s:
        yield s & -s
        s &= s - 1


def union(items):
    answer = 0
    for item in items:
        answer |= item
    return answer


def colourings(s, nbr):
    """All ordered independent covers, including all three isolate choices."""
    choices = []
    while s:
        a, b = s & -s, 0
        while True:
            c, d = a | (nbr[b] & s), b | (nbr[a] & s)
            if c & d:
                return
            if (c, d) == (a, b):
                break
            a, b = c, d
        s &= ~(a | b)
        choices.append([(a, b), (b, a)] if b else [(a, 0), (0, a), (a, a)])
    for split in product(*choices):
        yield union(a for a, _ in split), union(b for _, b in split)


def run(name, n, edges, left, right):
    P, A, B = (1 << n) - 1, mask(left), mask(right)
    Z = P & ~(A | B)
    nbr = [0] * (P + 1)
    for i, j in edges:
        nbr[1 << i] |= 1 << j
        nbr[1 << j] |= 1 << i
    for s in range(1, P + 1):
        nbr[s] = nbr[s & -s] | nbr[s & (s - 1)]
    independent = [s for s in range(P + 1) if not s & nbr[s]]
    assert all(nbr[1 << i] in independent for i in range(n))  # triangle-free
    assert A in independent and B in independent
    # Compute alpha independently for every induced subgraph.
    alpha = [max(t.bit_count() for t in independent if not t & ~s)
             for s in range(P + 1)]
    b = alpha[P]
    m = b - 2
    tops, nears, lower = ([s for s in independent if s.bit_count() == j]
                          for j in (b, b-1, m))
    lower = [s for s in lower if not s & ~Z]
    assert alpha[Z] <= m and all(i & A and i & B for i in tops)

    def covers(r, family):
        return all(i & r for i in family)

    def exact(rows):
        """0 fails an upper test, 1 passes upper only, 2 passes everything."""
        assert all(not r & nbr[r] for r in rows)
        assert all(not rows[i] & rows[j] for i, j in EDGES)
        result = 2
        for sites in SITES:
            allowed = P
            for i in sites:
                allowed &= ~rows[i]
            if len(sites) + alpha[allowed] > b + 1:
                result = min(result, int(len(sites) == 4))
        return result

    # Count every isolate option, even the nonmaximal ones. Check completeness
    # against independent row pairs separately for every ground set used.
    cache = {}

    def flips(ground):
        if ground not in cache:
            out = [(u, w) for k in subsets(ground) for u, w in colourings(k, nbr)]
            pool = [r for r in independent if not r & ~ground]
            assert sorted(out) == list(product(pool, pool))
            cache[ground] = out
        return cache[ground]

    pairs = [(y, v) for y, v in flips(Z) if covers(y | v, tops)]
    tau = min((y | v).bit_count() for y, v in pairs)
    assert tau == 2*m-1 and all(nbr[y | v] & (y | v) for y, v in pairs)
    frontier = valid = tested = upper = success = new_pins = singles = 0
    residual_results = set()
    for Y, V in pairs:
        L = Y | V
        small = L.bit_count() == tau
        frontier += small
        live = V.bit_count() < m
        if live:
            assert small and not Y & V and Y.bit_count() == m and V.bit_count() == m-1
            valid += 1
        active = [i for i in tops if not i & Y]
        near = [i for i in nears if not (i & A and i & B and i & Y)]
        direct = Z & ~(V | nbr[V])
        for T in independent:
            if T & L or not covers(T | V, tops):
                continue
            F = V | T
            F0 = Z & F
            inside = alpha[F0] >= m
            near_inside = any(not i & ~F for i in near)
            forced = union(Z & ~(s | nbr[s]) for s in subsets(F0)
                           if s.bit_count() == m-1 and not s & nbr[s])
            near_pins = union(i & ~F for i in near if (i & ~F).bit_count() == 1)
            if live:
                assert not direct & T or inside
                assert direct & ~forced == 0
                # Matchings via all Hall inequalities, and all tight exchanges.
                for H, slack in ((T & Z, 0), (T, 1)):
                    gap = {h: h.bit_count() - (nbr[h] & V).bit_count()
                           for h in subsets(H)}
                    ok = max(gap.values()) <= slack
                    assert ok == (not (near_inside if slack else inside))
                    if ok:
                        tight = {h | (V & ~nbr[h]) for h in gap if gap[h] == slack}
                        assert tight == {s for s in subsets(V | H)
                                         if not s & nbr[s] and s.bit_count() == m-1+slack}
                if not inside and not near_inside and forced & ~direct:
                    new_pins += 1
            comp_sets = []
            if live and not near_inside:
                for s in subsets(F):
                    if s.bit_count() != m or s & nbr[s]:
                        continue
                    comp = P & ~(s | nbr[s] | Y)
                    assert not comp & ~near_pins
                    comp_sets.append(comp)
            feasible = False
            for U, W in flips(P & ~F):
                K = U | W
                # Nontrivial components must see both colours collectively on
                # each active top. An isolate counts as both only if duplicated.
                upper_ok = (not near_inside and not near_pins & ~K
                            and covers(K, tops) and covers(K, near)
                            and covers(U, active) and covers(W, active))
                all_ok = (upper_ok and live and not inside and not forced & ~K
                          and covers(K, lower))
                score = exact((A, Y, B, U, V, W, T))
                assert score == int(upper_ok) + int(all_ok), (Y, V, T, U, W, score)
                tested += 1
                upper += upper_ok
                success += all_ok
                feasible |= all_ok
                if all_ok:
                    for comp in comp_sets:
                        used = comp & nbr[K]
                        assert comp.bit_count() <= 3 and used.bit_count() <= 2
                        assert (used & U).bit_count() <= 1 and (used & W).bit_count() <= 1
                    for q in points(forced):
                        assert all(i & (P & ~(F | nbr[q])) for i in active)
            if live:
                for q in points(direct & ~(Y | F | nbr[F])):
                    if not any(i & q for i in active):
                        residual_results.add(feasible)
                        singles += 1
                        residual = P & ~(F | q | nbr[q])
                        assert feasible == any(not r & ~residual and covers(r, active)
                                               for r in independent)
    print(name, m, tau, len(pairs), frontier, valid, new_pins, singles, tested, upper, success)
    assert upper and (name != "pin" or not success)
    assert name != "open" or success
    assert name != "swap" or new_pins
    assert name != "extend" or True in residual_results
    assert name != "empty" or False in residual_results


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("case m tau YV minimum live extraPins singleRow tested upper full")
    for case, data in CASES.items():
        run(case, *data)
