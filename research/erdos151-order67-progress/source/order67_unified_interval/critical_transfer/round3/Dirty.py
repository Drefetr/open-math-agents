"""Two checks for a unique bare edge. Run Cap.py and AuditCap.py separately."""
from itertools import combinations, combinations_with_replacement, product

import Cap
import AuditCap

if not __debug__:
    raise RuntimeError('Enable assertions')


def truncated(ds):
    # Contact zero is the unique endpoint of the bare edge at this exterior
    # vertex. On the way *to* it an overlap of one permits only promotion.
    k = len(ds)
    pairs = list(combinations(range(k), 2))
    for hs in product(range(4), repeat=len(pairs)):
        lower = max(sum(hs), sum(ds) - 25 + k)
        if 3 not in hs and lower > sum(hs):
            continue
        partners = [[] for _ in ds]
        for (i, j), h in zip(pairs, hs):
            partners[i].append((ds[j], h))
            partners[j].append((ds[i], 2 if i == 0 and h == 1 else h))
        extra = sum(Cap.payment(d, tuple(pts)) for d, pts in zip(ds, partners))
        yield 30*lower + extra + 55 - sum(Cap.PRICE[d] for d in ds)


def venn(ds):
    # Independent integer check in units of 1/60. Enumerate the exact cells
    # seen by two or three contacts. A loss of seven units already suffices.
    k = len(ds)
    assert 30*7 + 55 - sum(map(AuditCap.price, ds)) >= (5 if k == 2 else 88)
    cells = [m for m in range(1, 1 << k) if m.bit_count() > 1]
    for sizes in product(*(range(7 if cell.bit_count() == 2 else 3) for cell in cells)):
        loss = sum((2*cell.bit_count()-3)*s for cell, s in zip(cells, sizes))
        if loss >= 7:
            continue
        single = [d-sum(s for c, s in zip(cells, sizes) if c >> i & 1)
                  for i, d in enumerate(ds)]
        if min(single) < 0 or sum(single)+sum(sizes) > 25-k:
            continue
        for dirty in range(k):
            if ds[dirty] < 9:
                continue
            units = 60*(30*loss + 55 - sum(map(AuditCap.price, ds)))
            for i, d in enumerate(ds):
                choices = []
                for j, p in enumerate(ds):
                    if i == j:
                        continue
                    both = (1 << i) | (1 << j)
                    common = sum(s for c, s in zip(cells, sizes) if c & both == both)
                    if j == dirty and common == 1:
                        common = 2
                    choices.append((p, common))
                units += AuditCap.payment(d, tuple(choices))
            yield units


if __name__ == '__main__':
    for k, expected in [(2, -450), (3, 4020)]:
        first = [gap for dirty in range(9, 13)
                 for others in combinations_with_replacement(range(8, 13), k-1)
                 for gap in truncated((dirty, *others))]
        second = [gap for ds in combinations_with_replacement(range(8, 13), k)
                  for gap in venn(ds)]
        assert 60*min(first) == min(second) == expected
        assert min(first) + 21 >= (5 if k == 2 else 88)
        print('contacts', k, 'truncated', len(first), 'Venn', len(second),
              'minimum gap', min(first))
    assert 20*88 - 8*21 == 1592 > 25*715 + 42*55 - 665*28 == 1565
    assert 607*30 - 2*200 == 17810 > 17807
    assert 665*26 + 455*3 + 20*88 > 25*715 + 42*55
    print('At induced marked excess 26, no bare edge and slack at most two.')
