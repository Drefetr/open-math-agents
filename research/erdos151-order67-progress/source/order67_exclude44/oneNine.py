"""Fix the light link through three triangles when a nine sees just one nine."""
import csv
import sys
from collections import Counter
from itertools import permutations
from triangleNine import L, bits, catalog, forbidden, light, projections


def can_pair(g, x, y, h, v, j):
    # x,y are light. The root link g has positions x,y. Link h at x
    # has the root at v and y at j. Group A has exactly two positions.
    assert len(g[x]) == len(h[v]) == 3
    b, c = len(h[j]) - 1, len(g[y]) - 1
    if b > 2:
        return False
    root = projections(g, x, y)
    for m in projections(h, v, j):
        # Try both orders in A. All orders in B,C are covered at y.
        swapped = sum(1 << ((w & ~3) | ((w & 1) << 1) | ((w & 2) >> 1)) for w in bits(m))
        for u in (m, swapped):
            for f in root:
                z = forbidden(f, u, 2, b, c)
                if z and any(q & z == q for q in light(b, c)):
                    return True
    return False


def compatible(g, x):
    for h in L[:7]:
        for v, N in enumerate(h):
            if len(N) != 3:
                continue
            # An actual identification works for every y, even with a
            # fresh choice of group A ordering allowed in each triangle.
            pairs = {(y, j) for y in g[x] for j in N if can_pair(g, x, y, h, v, j)}
            if any(all((y, j) in pairs for y, j in zip(sorted(g[x]), P)) for P in permutations(N)):
                return True
    return False


witness = {25: 0, 34: 6, 63: 4, 65: 4}
cases = [(i, t, m) for i, n, t, s, m in catalog() if n == 9 and s == 1 and t != 10]
assert cases == [(25, 12, 256), (34, 12, 256), (63, 14, 256), (65, 14, 256)]
for i, t, m in cases:
    g, x = L[i], witness[i]
    assert len(g[x]) == 3 and all(not (m >> y & 1) for y in g[x] | {x})
    assert not compatible(g, x)
    print('Excluded', i, 'at light position', x, file=sys.stderr)

with open('domainTriangleNine.csv') as f:
    header, *rows = csv.reader(f)
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(header)
counts = Counter()
for r in rows:
    if r[0] == 'max9':
        if int(r[8]) == 1 and int(r[9]) != 10:
            continue
        assert int(r[3]) >= 10 and (int(r[8]) >= 2 or int(r[9]) == 10)
        counts[int(r[-1])] += 1
    out.writerow(r)
print('Survivors by e', sorted(counts.items()), file=sys.stderr)
assert counts == {35: 23, 36: 35, 37: 28, 38: 20, 39: 12, 40: 5}
