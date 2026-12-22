"""Exact high-cut relaxation for eight X, three V, sole Y, Y deficit-one XIII."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

U = (0, 1, 2, 3)
O = (4, 5, 6, 7)
X = U + O
V = (8, 9, 10)
Y, A, Q = 11, 12, 13
LEFT = U + V + (A,)
RIGHT = (Y,) + O + (Q,)
GROUP = (X, V, (Y,), (A,), (Q,))
TARGETS = (4, 2, 2, 2, 2, 2)
B = (10,) * 8 + (9,) * 3 + (11, 10, 9)
C = (8,) * 11 + (7, 7, 7)


def mask(vertices):
    return sum(1 << x for x in vertices)


XM = mask(X)
KNOWN_BARE_LOW = (1 << Q) - 1
YS = mask(LEFT)


def projections():
    twos = tuple(combinations(range(6), 2))
    threes = tuple(combinations(range(6), 3))
    for u_rows in combinations_with_replacement(twos, 4):
        remain = list(TARGETS)
        for row in u_rows:
            for j in row:
                remain[j] -= 1
        if min(remain) < 0:
            continue
        for a_row in threes:
            unused = [remain[j] - int(j in a_row) for j in range(6)]
            if min(unused) < 0:
                continue
            v_rows = tuple((j,) for j, count in enumerate(unused) for _ in range(count))
            assert len(v_rows) == 3
            rows = u_rows + v_rows + (a_row,)
            adj = [0] * 14
            for i, row in zip(LEFT, rows):
                for j in row:
                    neighbor = RIGHT[j]
                    adj[i] |= 1 << neighbor
                    adj[neighbor] |= 1 << i
            yield tuple(adj)


def possible_supports():
    rows = [(12, (6, 0, 0, 0, 0)),
            (12, (5, 0, 0, 1, 0)),
            (12, (5, 0, 1, 0, 0)),
            (12, (4, 1, 1, 0, 0)),
            (12, (3, 1, 1, 1, 0)),
            (13, (5, 3, 0, 0, 0)),
            (13, (6, 2, 0, 0, 0)),
            (13, (4, 3, 1, 0, 0)),
            (13, (4, 3, 0, 1, 0)),
            (13, (4, 3, 0, 0, 1))]
    for (n, counts) in rows:
        for subset in product(*(tuple(combinations(g, k)) for g, k in zip(GROUP, counts))):
            members = sum(subset, ())
            s = mask(members)
            grade = sum(B[i] for i in members)
            delta = sum(8 - C[i] for i in members)
            size = len(members)
            retained = 18 - n
            raw_slack = grade + 5 * (n - size) - retained - (84 if n == 12 else 95)
            short_cap = (4 if n == 12 else 1) - delta
            guarantee = 2 * (n - 11) + delta
            k = (s & (XM | 1 << Y)).bit_count()
            cover = (27 + 2 * k) if n == 12 else (20 + k)
            yield s, members, n, raw_slack, short_cap, guarantee, cover


ROWS = tuple(possible_supports())
Y_OPTION = (YS, 0, 2, 5, 24)


def support_options(adj):
    """Mark options: support, low excess allowance, pair swaps, exclusive mass, cover."""
    result = [[] for _ in X]
    for s, members, n, slack, short_cap, guarantee, cover in ROWS:
        if any(adj[i] & s for i in members):
            continue
        candidates = XM & ~s
        marks = [i for i in X if candidates & (1 << i) and not (adj[i] & ~s)]
        if not marks:
            continue
        over = short = 0
        for i, nb in enumerate(adj):
            if s & 1 << i:
                continue
            d = (nb & s).bit_count()
            if d > 2:
                over += d - 2
            elif d < 2:
                short += 2 - d
        # All X marks have both old high mates retained and their own crossing is 2.
        if short > short_cap or over > slack:
            continue
        low = min(slack - over, short_cap - short)
        for i in marks:
            option = (s, low, n - 10, guarantee, cover)
            if compatible(i, option, Y, Y_OPTION):
                result[i].append(option)
    return result


def compatible(i, root, j, other):
    s, low, k, _, _ = root
    t, low_other, k_other, _, _ = other
    common = (s & t & KNOWN_BARE_LOW).bit_count()
    return (
        (not s & 1 << j or common <= k_other + low)
        and (not t & 1 << i or common <= k + low_other)
    )


def count_completions(choices):
    """Pairwise overlap and marked foreign cover. Does not authorize exact low lifts."""
    if not all(choices):
        return 0
    if sum(min(row[3] for row in opts) for opts in choices) > 24:
        return 0
    order = sorted(X, key=lambda i: len(choices[i]))
    found = 0
    assigned = {}

    def go(left, cost):
        nonlocal found
        if not left:
            if any(cost - o[3] + 5 > o[4] for o in assigned.values()):
                return
            found += 1
            return
        i, *rest = left
        for opt in choices[i]:
            nxt = cost + opt[3]
            if nxt + sum(min(o[3] for o in choices[j]) for j in rest) > 24:
                continue
            if not all(compatible(i, opt, j, other) for j, other in assigned.items()):
                continue
            assigned[i] = opt
            go(rest, nxt)
            del assigned[i]

    go(order, 0)
    return found


def main():
    stats = Counter()
    for adj in projections():
        stats['graphs'] += 1
        opts = support_options(adj)
        if all(opts):
            stats['with-local'] += 1
        count = count_completions(opts)
        if count:
            stats['with-simultaneous'] += 1
            stats['choices'] += count
            print('SURVIVOR', adj, count)
    assert stats == Counter({'graphs': 5390, 'with-local': 644}), stats
    print(f"{stats['graphs']} high cuts, {stats['with-local']} locally feasible cuts, "
          f"{stats['with-simultaneous']} simultaneous cuts, {stats['choices']} choices")


if __name__ == '__main__':
    main()
