"""Integer replay for Order67Residual31.md. Python 3.10+, no dependencies."""
from functools import cache
from itertools import combinations



@cache
def cap(s, c):
    """Upper bound for exterior survivors, a=24, maximum k=10, all exterior high."""
    if c < 0:
        return -1
    # At c=6 three survivors all cost two and every pair must be bare.
    if c == 6 and s > 0:
        return 2
    if not s:
        return 0
    if c >= 24*s:
        return 43
    for n in range(43, 0, -1):
        options = []
        for q in range(min(7, c) + 1):
            child = c - 24 + 10*q
            if child < 0:
                continue
            lo = max(0, n - 1 - cap(s-1, child))
            if lo <= min(s, n-1, 13-q):
                options.append((q, lo))
        if not options:
            continue
        # Minimum forced degree sum at each total active-contact cost.
        best = {0: 0}
        for _ in range(n):
            nxt = {}
            for b, v in best.items():
                for q, d in options:
                    if b+q <= c:
                        nxt[b+q] = min(nxt.get(b+q, 100000), v+d)
            best = nxt
        if min(best.values(), default=99999) <= 2*(n*n//3):
            return n
    return 0


def example():
    # Abstract membership data only. No graph realisation asserted.
    # 8 tens, 8 nines, 8 eights. The five roots hit disjoint pairs.
    k = [10]*8 + [9]*8 + [8]*8
    active = [0]*24
    for i in range(5):
        active[i] = active[16+i] = 1 << i
    # Each pair once plus a five-cycle, three singles per root, eight zeros.
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(5), 2)]
    cycle = [(1 << i) | (1 << ((i+1)%5)) for i in range(5)]
    outside = [(m, 3) for m in pairs] + [(m, 2) for m in cycle]
    outside += [(1 << i, 2) for i in range(5) for _ in range(3)] + [(0, 2)]*8
    assert len(outside) == 38 and sum(k) == 216
    assert sum(q for _, q in outside)+10 == 24*13-sum(k)
    for i in range(5):
        assert sum(bool(m & (1 << i)) for m, _ in outside) == 9
    margins = []
    for T in range(1, 32):
        t = T.bit_count()
        c = 24*(13-t) - sum(d for m, d in zip(active, k) if not m & T)
        remaining = [q for m, q in outside if not m & T] + [2]*(5-t)
        assert sum(remaining) <= c and len(remaining) <= cap(13-t, c)
        # Single-extension test using the actual retained active identities.
        assert all(c + 10*q >= 24 for q in remaining)
        margins.append(c-sum(remaining))
    print('31 aggregate tests passed, minimum contact margin', min(margins))
    assert sum(margins) == sum(
        24*(13-T.bit_count()) for T in range(1, 32)
    ) - sum(d*((1 << (5-m.bit_count()))-1) for m, d in zip(active,k)) - sum(
        q*((1 << (5-m.bit_count()))-1) for m, q in outside
    ) - 15*10


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Run with assertions enabled')
    for E in (20, 22, 24):
        # Vertices in the hit set have at most p-1 internal neighbours.
        assert all(p*min(10, 8+p-1) < E for p in (0, 1, 2))
        print('E', E, 'caps for p=3,4,5,6', [cap(8, 10*p-E) for p in range(3, 7)])
        print('p=3, hit set not a triangle:', cap(8, 28-E))
    assert [cap(8, 30-E) for E in (20,22,24)] == [5,4,2]
    assert cap(8, 6) == 2
    for a in (25, 26):
        for p in (0, 1, 2):
            C = p*(8+p-1)-14
            if p < 2:
                assert C < 0
            else:
                assert C == 4 and (a-C+9)//10 == 3 and C//3 == 1
    example()


def hall_witness(labels):
    """Labels are five-bit masks of the positions in one ambient neighbourhood.
    Return root-to-position assignment (None for dummy) or a deficient mask.
    """
    labels = list(labels)
    assert len(labels) <= 13 and all(0 <= m < 32 for m in labels)
    extended = labels + [31]*(13-len(labels))
    bad = [t for t in range(1, 32) if sum(bool(m & t) for m in extended) < t.bit_count()]
    owner = [-1]*13

    def augment(i, seen):
        for j, m in enumerate(extended):
            if not m & (1 << i) or j in seen:
                continue
            seen.add(j)
            if owner[j] == -1 or augment(owner[j], seen):
                owner[j] = i
                return True
        return False

    ok = all(augment(i, set()) for i in range(5))
    assert ok == (not bad)
    if bad:
        return {'deficient': bad[0]}
    return {'assignment': [j if (j := owner.index(i)) < len(labels) else None for i in range(5)]}


if __name__ == '__main__':
    # Every singleton passes but roots 0 and 1 compete for one position.
    example_link = [3, 4, 8, 16] + [0]*9
    assert hall_witness(example_link) == {'deficient': 3}
    assert 'assignment' in hall_witness(example_link[:-1])
    assert 'assignment' in hall_witness([1, 2, 4, 8, 16] + [0]*8)
    print('Hall witness tests passed')
