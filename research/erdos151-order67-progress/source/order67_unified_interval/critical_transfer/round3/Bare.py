"""One to three internal bare edges. Run after Cap.py and AuditCap.py."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

import Cap
import AuditCap

if not __debug__:
    raise RuntimeError("Enable assertions")


def labels(contacts):
    local = [(d, b) for d in range(8, 13) for b in range(min(3, d-8)+1)]
    for row in combinations_with_replacement(local, contacts):
        if 1 <= sum(b for d, b in row) <= 3:
            yield row


def truncated(row):
    k = len(row)
    pairs = list(combinations(range(k), 2))
    degree = sum(d for d, b in row)
    for hs in product(range(4), repeat=len(pairs)):
        lower = max(sum(hs), degree-25+k)
        if 3 not in hs and lower > sum(hs):
            continue
        pts = [[] for _ in row]
        for (i, j), h in zip(pairs, hs):
            for x, y in [(i, j), (j, i)]:
                d, b = row[y]
                value = h
                if h == 1 and b:
                    value = 2
                if h == 2 and b >= 2:
                    value = 3
                pts[x].append((d, value))
        if hs == (1, 1, 1):
            # All pair cells must be distinct, since a triple cell costs
            # only two units of union deficit. Only one orientation can fail.
            assert row == ((8, 0), (8, 0), (9, 1))
            assert pts[0][1] == (9, 2)
            pts[0][1] = (9, 1)
        paid = sum(Cap.payment(d, tuple(group)) for (d, b), group in zip(row, pts))
        yield 30*lower + paid + 55 - sum(Cap.PRICE[d] for d, b in row)


def exact(row):
    # Reconstruct actual intersections using exclusive Venn cells. When
    # they are disjoint a partner cannot block more than b one-hit cells.
    k = len(row)
    cells = [m for m in range(1, 1 << k) if m.bit_count() >= 2]
    for sizes in product(*(range(7 if m.bit_count() == 2 else 3) for m in cells)):
        loss = sum((2*m.bit_count()-3)*s for m, s in zip(cells, sizes))
        if loss >= 7:
            continue
        private = [d-sum(s for m, s in zip(cells, sizes) if m >> i & 1)
                   for i, (d, b) in enumerate(row)]
        if min(private) < 0 or sum(private)+sum(sizes) > 25-k:
            continue
        common = {}
        for i, j in combinations(range(k), 2):
            pair = (1 << i) | (1 << j)
            common[i, j] = common[j, i] = sum(s for m, s in zip(cells, sizes)
                                               if m & pair == pair)
        # Maximal subsets of blocked single overlaps, separately for each
        # target vertex. A possible common triple relaxes the budget.
        choices = []
        for i, (d, b) in enumerate(row):
            one = [j for j in range(k) if i != j and common[i, j] == 1]
            limit = len(one) if b and k == 3 and sizes[-1] else min(b, len(one))
            choices.append(combinations(one, limit))
        for blocked in product(*choices):
            total = 60*(30*loss + 55 - sum(AuditCap.price(d) for d, b in row))
            for i, (d, _) in enumerate(row):
                partners = []
                for j, (p, b) in enumerate(row):
                    if j == i:
                        continue
                    h = common[i, j]
                    if i in blocked[j]:
                        h = 2
                    elif h == 2 and b > 1:
                        h = 3
                    partners.append((p, h))
                total += AuditCap.payment(d, tuple(partners))
            yield Fraction(total, 60)


def check():
    for k in (2, 3):
        # Omitted Venn cases pay directly even without payments.
        target = 5 if k == 2 else 88
        assert 30*7+55-55*k >= target
        for budget in (1, 2, 3):
            rows = [r for r in labels(k) if sum(b for _, b in r) == budget]
            a = [s for row in rows for s in truncated(row)]
            b = [s for row in rows for s in exact(row)]
            assert min(a)+15*budget >= target and min(b)+15*budget >= target
            print(k, budget, len(a), min(a), len(b), min(b))
    # Z=28, B=2 and N>=20. Retain the 5 per two and 77 per excess
    # contact at k>=4, then substitute k2 >= 55-u-2N-H.
    assert all(215*k-695 >= 88+77*(k-3) for k in range(4, 14))
    assert 5*55+78*20-15*16 == 1595 > 25*715+42*55-665*28 == 1565
    # Z=30, B=3 and N>=15.
    assert 88*15-15*24 == 960 > 25*715+42*55-665*30 == 235
    assert 660*30+78*15 == 20970 > 19770+120*3 == 20130
    assert 19770+120*2-660*28 == 1530 < min(78*20, 78*15+450, 78*19+60)
    # B>=4, e>=24.
    assert 607*(24+8)-200*4 > 17807


if __name__ == '__main__':
    check()
