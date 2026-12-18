"""Rebuild a selected profile group, or propagate the 36-edge exclusion."""
import csv
import sys
from collections import Counter
from matchExtrema36 import step

with open('domainMatched36.csv') as f:
    reader = csv.reader(f)
    header = next(reader)
    rows = [(key, *map(int, rest)) for key,*rest in reader]
selected = [r for r in rows if r[0] == 'heavy10' and r[-1] == 36]
assert Counter(r[-2] for r in selected) == {19:21, 20:65}
assert max(40+r[-3]-2*r[-2] for r in selected) == 9
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(header)
if len(sys.argv) > 1:
    out.writerows(r for r in selected if r[-2] == int(sys.argv[1]))
else:
    rows = [r for r in rows if r not in selected]
    while (after := step(rows)) != rows:
        print(Counter((r[0],r[-1]) for r in set(rows)-set(after)), file=sys.stderr)
        rows = after
    assert all(r[-1] <= 35 for r in rows if r[0] in ('heavy10','min10'))
    out.writerows(rows)
