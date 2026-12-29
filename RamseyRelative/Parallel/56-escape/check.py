"""Direct verification. No imports from either index search."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise SystemExit("enable assertions")


def thirteen():
    v = range(13)
    subsets = [frozenset(i for i in v if mask >> i & 1) for mask in range(8192)]
    edges = {frozenset((i, j)) for i, j in combinations(v, 2)
             if j-i in (1, 5, 8, 12)}

    def induced(x):
        return {e for e in edges if e <= x}

    n = [set().union(*(e for e in edges if i in e)) - {i} for i in v]
    assert all(len(s) == 4 and not induced(s) for s in n)
    assert all(j in n[i] or n[i] & n[j] for i, j in combinations(v, 2))
    independent = [x for x in subsets if not induced(x)]
    assert max(map(len, independent)) == 4
    s = n[0]
    a = [x for x in independent if len(x) == 4 and 0 not in x]
    b = sorted((x for x in independent if len(x) == 4 and 0 in x),
               key=lambda x: sorted(x))
    single = [t for t in a if len(t & s) == 1]
    print("13 supports A B P", len(a), len(b), len(single))

    data = Path(__file__).with_name("Hits13.txt").read_text().splitlines()
    cert = [tuple(map(int, row.split())) for row in data]
    expected = []
    rows = []
    for mask, x in enumerate(subsets):
        e = induced(x)
        if len(e) <= 3 and all(t & x for t in a):
            expected.append((mask, len(e), sum(2**i for i, t in enumerate(b) if not t & x)))
            assert len(x - s) <= len(e)
            rows.append((x, e))
    assert sorted(cert) == expected
    pairs = damages = 0
    for (x, e), (y, f) in combinations_with_replacement(rows, 2):
        if len(e | f) <= 3:
            assert any(not t & (x | y) for t in b)
            pairs += 1
    for x, e in rows:
        out = x - s
        for d in subsets:
            if len(d) <= 3 and out <= d:
                remain = {i for t in single if not t & d for i in t & s}
                charge = len(e) + len(d - out) + sum(
                    len(n[j] & (s - d)) for j in d - s - out)
                assert charge + len(remain) >= 4
                damages += 1
    print("13 masks hits compatible_pairs damage_cases", len(subsets), len(rows), pairs, damages)
    print("13 mu delta price", 4, 4, 4)

    def path(x, y, share):
        assert all(t & x and t & y for t in a)
        assert all(t & (x | y) for t in b)
        assert len(induced(x) | induced(y)) == 4
        forced = {i for t in a if len(t & (x | y)) == 1 for i in t & (x | y)}
        assert share == (x & y) - forced
        for t in a + b:
            count = len(t & x) + len(t & y) - len(t & share)
            assert count >= (1 if 0 in t else 2)
        cost = len(induced(x)) + len(induced(y))
        print("13 path separate shared forbidden", cost, cost-len(induced(share)), sorted(forced))

    path({1, 2, 5, 8, 12}, {1, 2, 3, 7, 10}, {1, 2})
    path({0, 1, 2, 6, 9}, {0, 1, 2, 6, 9}, {0})


def seven_bits():
    # Diameter proof in Hamming.md identifies all supports. Here a=2.
    v = range(128)
    balls = [{x for x in v if (x ^ y).bit_count() <= 2} for y in v]
    s = {x for x in v if x.bit_count() >= 5}
    assert len(s) == 29 and all(len(t) == 29 for t in balls)
    # Keep weights 6 and 7, plus weight 5 with both zeros in a common block.
    f = {x for x in s if x.bit_count() >= 6 or any(
        (x | block) == 127 for block in (0b0000111, 0b0011000, 0b1100000))}
    a = [t for t in balls if 0 not in t]
    b = [t for t in balls if 0 in t]
    single = [t for t in a if len(t & f) == 1]
    assert all(t & f for t in a) and all(len(t & s) >= 2 for t in a)
    print("cube 7 degree A B F single", len(s), len(a), len(b), len(f), len(single))
    for name, pool, family in (("single", v, single), ("B", range(1, 128), b)):
        counts = [sum(i not in t and j not in t for t in family)
                  for i, j in combinations(pool, 2)]
        assert min(counts) > 0
        print("cube 7", name, "pairs min_misses", len(counts), min(counts))


thirteen()
seven_bits()
