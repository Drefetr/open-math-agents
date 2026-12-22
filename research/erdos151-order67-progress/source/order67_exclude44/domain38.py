"""Propagate the 38-edge exclusion to the synchronised numerical domain."""
import csv
import sys
from collections import defaultdict, Counter

with open('syncDomain.csv') as src:
    data = csv.reader(src)
    header = next(data)
    rows = [(name, *map(int, fields)) for name, *fields in data]

# For a 38-edge pivot, a ten outside its closed neighbourhood
# must improve s by at least two. Follow these strict increases.
best = defaultdict(lambda: -1)
for name, D, a, b, f, B, j, k, s, t, e in rows:
    if name == 'any10' and e < 38 and k <= f-2:
        best[a,b,f] = max(best[a,b,f], s)

def possible(row):
    name, D, a, b, f, B, j, k, s, t, e = row
    if D == 9 or e < 38:
        return True
    assert e == 38
    return name == 'any10' and k <= f-2 and best[a,b,f] >= s+2

out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(header)
kept = [row for row in rows if possible(row)]
out.writerows(kept)
for key in ['heavy10','min10','any10','max9']:
    edges = Counter(r[-1] for r in kept if r[0] == key)
    print(key, sum(edges.values()), sorted(edges.items()), file=sys.stderr)
