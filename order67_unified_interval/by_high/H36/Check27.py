"""H36-A27. Exact arithmetic for one record, independently of the large peeling DP."""
from collections import Counter
import csv
from fractions import Fraction
import gzip
from itertools import combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")



def inputs():
    from Inputs import check
    path=check()
    with gzip.open(path, "rt") as f:
        rows = [tuple(map(int, r)) for r in list(csv.reader(f))[1:] if r[:2] == ["36", "27"]]
    assert rows == [(36, 27, 34, 46, 34, 1, 1 << 88, 88, 88, 0)]
    path=check(True)
    with path.open() as f:
        pops = [tuple(map(int, r[1:])) for r in list(csv.reader(f))[1:] if r[0] == "125"]
    assert [r[0] for r in pops] == [41, 51, 52, 53, 54, 62, 63, 64]
    return pops


def links(h):
    # Start with a shortest odd cycle. Each next position has an independent
    # set of earlier neighbours. Repetitions do not affect the minimum.
    def extend(k, edges):
        if k == h:
            if all(sum(i in e for e in edges) >= 2 for i in range(h)):
                yield edges
            return
        for t in range(1 << k):
            if not any((t >> i) & (t >> j) & 1 for i, j in edges):
                yield from extend(k + 1, edges + [(i, k) for i in range(k) if t >> i & 1])
    for k in range(5, h + 1, 2):
        yield from extend(k, [(i, (i + 1) % k) for i in range(k)])


def family_bound():
    for h, size in zip((5, 6, 7), (1, 5, 86)):
        histogram = Counter()
        for edges in links(h):
            outside = set()
            for t in range(1 << (h - 1)):
                uncut = [(i, j) for i, j in edges if not ((t >> i) ^ (t >> j)) & 1]
                assert uncut
                if len(uncut) == 1:
                    outside.update(uncut[0])
            histogram[len(outside)] += 1
        assert sum(histogram.values()) == size and h + min(histogram) >= 9
        print("link", h, "forced exterior positions", dict(sorted(histogram.items())))
    # Marked exterior size n, actual cut c <= 12, at least four inactive lows.
    for n in range(4, 9):
        assert 9 * n > 24 + 2 * (n * n // 3)


def comparisons():
    # T12(65-i), i=0..13 from integration/deletion.py, OVERLAP.
    floors = (365, 350, 334, 319, 303, 289, 275, 261, 250, 237, 225, 213, 201, 190)
    theta = [0] * 10 + [6, 16, 30, 44]
    phi = [(theta[w // 2] + theta[(w + 1) // 2]) // 2 for w in range(27)]
    g = [29 * w - phi[w] for w in range(27)]
    assert min(58*i - theta[i] + 2*(i*i + f) - 66*i for i, f in enumerate(floors)) == 564
    for i in range(14):
        for k in range(14):
            assert 2*g[i+k] >= 58*(i+k) - theta[i] - theta[k]
    assert max(y-x for x, y in zip(phi, phi[1:])) <= 7
    assert not any(phi[:19])
    for b in range(14):
        for h in range(14-b):
            w = 2*b + h
            if h == 0:
                assert g[w] <= 534 + 44*max(0, b-9)
            elif b >= 6 and h >= 5:
                assert g[w] <= 522 + 26 + 29*(7-h)
            elif b <= 5:
                assert g[w] <= 522 + 29*(8-h)
    assert 27*15 < 18*27 - 46 - 12
    return 66*564 + 51*16 + 56


def coverage():
    # Historical private-group caps from inactive_recurrence/Coverage.md.
    zmax = (17, 13, 8, 5, 2, 0)
    caps = ([21, 27], [18, 26, 30], [24, 30, 33, 35], [22, 26], [], [])
    f = {}
    for d in range(8, 14):
        choices = []
        for i in range(zmax[d-8]+1):
            q = 40 - zmax[d-8] + i
            table = caps[d-8]
            cap = table[i] if i < len(table) else d * min(5, 14-d)
            choices.append(12 * (q + max(q, 2*q-cap)))
        f[d] = min(choices)
    assert list(f.values()) == [576, 696, 828, 936, 1080, 1284]
    prices = dict(zip(range(8, 14), (7, 22, 27, 27, -65, 0)))

    def pay(d, p):
        return Fraction(max(0, f[d+1]-f[d]-24*(13-p)), 13-d)

    for k in range(14):
        for ds in combinations_with_replacement(range(8, 13), k):
            for j in range(k+1):
                eta = max(0, sum(ds)-27+k-j)
                singles = max(0, sum(ds[:j])-(1 if j == 1 else 2)*eta)
                cost = 12*eta + Fraction(24*singles, 5) + 12*max(0, sum(ds)-2*(27-k+j))
                if k == 2 and j == 0:
                    x, y = ds
                    cost = min(24, pay(x, y) + pay(y, x))
                assert 30+cost >= sum(prices[d] for d in ds) + Fraction(108*j, 5)
    for d in range(8, 14):
        for slack in range(14-d):
            value = (13-d-slack)*(24*d-prices[d])-f[d]
            assert value <= 349 - 269*(d-8) - 185*slack - 4*(d == 11)


def check():
    pops = inputs()
    family_bound()
    lower = comparisons()
    assert lower == 38096
    coverage()
    for id_, *p in pops:
        assert sum(p) == 27 and sum(d*t for d, t in enumerate(p, 8)) == 250
        # B <= (5a-D)/2. Test full 40-vertex exterior and joint cut/slack.
        options = []
        max_score = 0
        for B in range((5*27-46)//2 + 1):
            for u in range(13):
                c = 12-u
                assert (5*27-46-2*B)+c == 13*27-250-2*B-u
                if 5*(269*34+418*B+185*u+4*max(0, p[3]-2*B))+108*c <= 5*10623:
                    options.append((B, u))
                # The score argument works even when coverage fails.
                for m in range(5, 36-88//4+1):
                    marked = 8*4 + 9*m - c  # lower bound on exterior marked degree sum
                    upper = (522*67 + 44*88 + 12*(36-m) - 29*(46+u)
                             + 26*m + 29*(8*4+7*m-marked))
                    assert upper == 38292-44*m-58*u < lower
                    max_score = max(max_score, upper)
        assert max_score == 38072
        assert options == [(B, u) for B, cap in enumerate([7, 4, 2]) for u in range(cap+1)]
        print(id_, p, "coverage choices", len(options), "score", max_score, "<", lower)
    print("H36-A27 verified")


if __name__ == "__main__":
    check()
