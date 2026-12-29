"""Two independent checks of the extra triangle-free witnesses for Crossing.md."""
from itertools import combinations

# Rank, order and undirected steps, with zero-based residues.
SEEDS = (
    (14, 71, (4, 9, 14, 15, 16, 33, 35)),
    (15, 77, (2, 11, 16, 17, 21, 24, 31)),
    (16, 85, (1, 7, 17, 19, 23, 32, 35, 37)),
    (17, 90, (6, 8, 9, 27, 28, 38, 40, 45)),
    (18, 98, (1, 8, 14, 18, 25, 29, 31, 34, 41)),
    (20, 115, (12, 14, 18, 19, 22, 29, 45, 49, 53, 55)),
)


def by_vertex(rank, n, steps):
    """Anchor at zero. Either take a minimum-degree vertex or two neighbours."""
    mask = (1 << n) - 1
    row = [0] * n
    for i in range(n):
        for d in steps:
            j = (i+d) % n
            row[i] |= 1 << j
            row[j] |= 1 << i
    assert all(0 < d <= n//2 for d in steps)
    assert all(not row[i] >> i & 1 for i in range(n))
    assert all(not row[i] & row[j] for i, j in combinations(range(n), 2)
               if row[i] >> j & 1)
    visits = 0

    def large(s, need):
        nonlocal visits
        visits += 1
        if need <= 0:
            return True
        if s.bit_count() < need:
            return False
        degree = n
        left = s
        while left:
            b = left & -left
            left ^= b
            i = b.bit_length() - 1
            d = (row[i] & s).bit_count()
            if d < degree:
                v, degree = i, d
                if d == 0:
                    break
        if s.bit_count() < need + degree:
            return False
        s ^= 1 << v
        if large(s & ~row[v], need-1):
            return True
        # A solution containing at most one neighbour could take v instead.
        # For the others, branch on their first neighbour and one later one.
        near = s & row[v]
        while near:
            b = near & -near
            i = b.bit_length() - 1
            s ^= b
            near ^= b
            rest = near & ~row[i]
            while rest:
                c = rest & -rest
                rest ^= c
                j = c.bit_length() - 1
                if large(s & ~(row[i] | row[j] | c), need-2):
                    return True
        return False

    assert not large(mask & ~(row[0] | 1), rank)
    return sum(x.bit_count() for x in row) // 2, visits


def by_gaps(rank, n, steps):
    """Rotate a shortest clockwise gap to the beginning, then cover by cliques."""
    forbidden = set(steps) | {n-d for d in steps}
    assert 0 not in forbidden
    assert not any((a+b) % n in forbidden for a in forbidden for b in forbidden)
    visits = 0

    def large(candidates, need, adj):
        nonlocal visits
        visits += 1
        if need == 0:
            return True
        if candidates.bit_count() < need:
            return False
        remaining = candidates
        blocks = 0
        branch = []
        while remaining:
            blocks += 1
            choices = remaining
            while choices:
                i = choices.bit_length() - 1
                remaining ^= 1 << i
                choices &= remaining & adj[i]
                if blocks >= need:
                    branch.append(i)
        # An independent need-set must meet some block numbered at least need.
        for i in reversed(branch):
            candidates ^= 1 << i
            if large(candidates & ~adj[i], need-1, adj):
                return True
        return False

    for gap in range(1, n//(rank+1)+1):
        if gap in forbidden:
            continue
        disallowed = forbidden | set(range(gap)) | set(range(n-gap+1, n))
        adj = [sum(1 << ((i+d) % n) for d in disallowed) for i in range(n)]
        available = ((1 << n)-1) & ~(adj[0] | adj[gap])
        assert not large(available, rank-1, adj)
    return n * len(forbidden) // 2, visits


def check():
    assert __debug__
    lower = {1: 2, 4: 13, 5: 17, 6: 22, 7: 27, 12: 58, 13: 63}
    for rank, n, steps in SEEDS:
        a, v = by_vertex(rank, n, steps)
        b, g = by_gaps(rank, n, steps)
        assert a == b
        print('rank, order, edges, vertex calls, gap calls:', rank, n, a, v, g)
        lower[rank] = n
    for n in range(14, 32):
        lower[n] = max(lower.get(n, 0), max(
            lower[i] + lower[n-i] + i+1 for i in range(1, 1+n//2)
            if i in lower and n-i in lower))
    assert lower[16] + 17 >= 96
    for n in range(12, 32):
        assert lower[n] + (15 if n < 14 else 13 if n < 16 else 12) >= 6*n
    print('merge bounds:', *(lower[n] for n in range(12, 32)))
    # Directly replay the additional splits and the base block for high.
    def merge(i, j):
        assert 1 <= i <= j and 3 <= j
        lower[i+j] = max(lower.get(i+j, 0), lower[i] + lower[j] + i + 1)

    for i, j in ((18, 20), (20, 20), (1, 40), (21, 21), (20, 40),
                 (38, 40), (40, 40), (40, 41), (40, 42), (41, 42),
                 (40, 60), (21, 80), (42, 60)):
        merge(i, j)
    extra = (78, 80, 81, 82, 83, 100, 101, 102)
    assert all(7*n <= lower[n] + 24 for n in extra)
    print('extra exclusions:', *((n, lower[n]) for n in extra))
    for t in range(31, 71):
        if t >= 32:
            merge(16, t-16)
        assert 6*t <= lower[t] + 8
        merge(t, 80)
        assert 7*(t+80) <= lower[t+80] + 24
    assert lower[40] + 41 >= 7*40
    print('checked ranks 111 through 150 and stride 40')


if __name__ == '__main__':
    check()
