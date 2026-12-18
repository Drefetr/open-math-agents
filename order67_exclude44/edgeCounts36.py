"""Select the extreme residual ten counts, or output the remaining domain."""
import csv
import sys

with open('domainSeven19.csv') as source:
    header, *rows = csv.reader(source)

def group(r):
    if r[0] != 'heavy10' or r[-1] != '36':
        return 0
    t = int(r[-2])
    z = int(r[4]) - 1 - int(r[7])
    if (t, z) in {(19, 6), (20, 1), (20, 7)}:
        return t
    return 0

assert sum(group(r) == 19 for r in rows) == 7
assert sum(group(r) == 20 for r in rows) == 13
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(header)
k = int(sys.argv[1]) if len(sys.argv) > 1 else 0
out.writerows(r for r in rows if group(r) == k)
