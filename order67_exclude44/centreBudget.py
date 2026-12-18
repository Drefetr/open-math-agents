"""Numerical checks for the centre capacity argument at a nine."""
from collections import Counter
import csv
import sys
from triangleNine import L, catalog

# Nominal bounds at an arbitrary nine before the new restriction.
marked = list(catalog())
assert all(t >= 14 for i, n, t, h, m in marked if n == 9
           and any(len(N) == 4 and not m >> x & 1 for x, N in enumerate(L[i])))
for b in range(8, 23, 2):
    a = 23 - b
    for s in range(max(0, 9 - a), min(9, b - 1) + 1):
        for t in range(10, 17):
            e = 20 + b // 2 + t - s
            r = a - (9 - s)
            assert 2 * e + r == 54 + 2 * t - s
            if e == 40 and t - s <= 11:
                assert r <= 1
    for cut in range(8 * a + 1):
        if 2 * min(8 * a + cut, 12 * a) + 29 * b - cut < 6 * (92 + b // 2):
            continue
        assert 184 - 10 * b <= cut <= 2 * b and b >= 16
        if b == 16 and 8 * a - cut <= 24:
            assert cut == 32 and 24 * a + 29 * b - cut == 6 * (92 + b // 2)

with open('domainFixedLight.csv') as f:
    header, *rows = csv.reader(f)
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(header)
counts = Counter()
for row in rows:
    if row[0] != 'max9':
        continue
    b, s, t, e = (int(row[i]) for i in (3, 8, 9, 10))
    if b < 18 or 2 * t - s > 20:
        continue
    assert 36 <= e <= 37
    counts[b, e] += 1
    out.writerow(row)
assert counts == {(18, 36): 3, (18, 37): 1, (20, 36): 3, (20, 37): 1,
                  (22, 36): 2, (22, 37): 1}
print('Maximum-nine profiles', sorted(counts.items()), file=sys.stderr)
