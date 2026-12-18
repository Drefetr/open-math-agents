"""Select s=5 at one link size, or write the reduced domain."""
import csv
import sys

with open('domainEdgeCounts36.csv') as source:
    header, *rows = csv.reader(source)

def group(r):
    if r[0] == 'heavy10' and r[-1] == '36' and r[-3] == '5':
        return int(r[-2])
    return 0

assert sum(group(r) == 19 for r in rows) == 9
assert sum(group(r) == 20 for r in rows) == 12
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(header)
k = int(sys.argv[1]) if len(sys.argv) > 1 else 0
out.writerows(r for r in rows if group(r) == k)
