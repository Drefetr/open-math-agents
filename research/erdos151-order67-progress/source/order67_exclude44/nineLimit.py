"""Check the 11-residual code and update the maximum-nine table."""
import csv
from proof import bound, graph, read
import sys

code = 8624533838211272
assert [t for t,*w in (map(int, line.split()) for line in open('first10.txt')) if max(w)<=1] == [code]
cuts = read(sys.argv[1])
lower = bound(graph(code), cuts, [0]*11)
assert len(cuts) == 3507 and max(lower) >= 2
print(len(cuts), lower, file=sys.stderr)
with open('domainCharge.csv') as f:
    header,*rows = csv.reader(f)
remove = [r for r in rows if r[0]=='max9' and r[3]=='8' and int(r[-1])<=36]
assert len(remove)==5 and {int(r[6]) for r in remove}==set(range(5))
out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(header)
out.writerows(r for r in rows if r not in remove)
