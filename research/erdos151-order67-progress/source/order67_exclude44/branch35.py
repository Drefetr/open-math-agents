"""Record which maximum-degree cases still need testing at H with e=35."""
import csv
import sys
from collections import Counter

with open('domainContact35.csv') as source:
    data = csv.reader(source)
    header = next(data)
    profiles = [tuple(map(int,r[1:])) for r in data if r[0]=='heavy10' and r[-1]=='35']
assert len(profiles) == 453
out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(header+['degree8','degree7_with_ten','degree7_only_nines'])
counts = Counter()
for row in profiles:
    D,a,b,f,B,j,k,s,t,e = row
    x,y,z = a-10+j+k,b-j,f-1-k
    assert x+y+z == 12 and y+2*z == 44-2*t+s
    def allowed(d):
        if not z:
            return False
        n = 11-d
        u = min(n,z-1)
        return 2*u+min(n-u,y) >= 42-2*t+int(t>=19)
    # If degree seven occurs only at nines, all tens have degree at most six.
    nine = y>=1 and 6*x+7*y+6*z>=70
    flags = (allowed(8),allowed(7),nine)
    assert any(flags)
    for i,v in enumerate(flags):
        counts[t,i] += v
    out.writerow(['heavy10',*row,*map(int,flags)])
for t in range(16,21):
    print(t,*(counts[t,i] for i in range(3)),file=sys.stderr)
