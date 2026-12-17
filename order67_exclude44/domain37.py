"""Propagate the extremal 37-edge exclusion to other pivot choices."""
import csv
import sys
from collections import Counter,defaultdict
with open("domain38.csv") as src:
    data=csv.reader(src)
    header=next(data)
    rows=[(key,*map(int,fields)) for key,*fields in data]
best=defaultdict(lambda:-1)
for key,D,a,b,f,B,j,k,s,t,e in rows:
    if key=='heavy10' and e<=36:
        best[a,b,f]=max(best[a,b,f],s)
def keep(row):
    key,D,a,b,f,B,j,k,s,t,e=row
    if D==9:
        return True
    if key in ('heavy10','min10') and e>=37:
        return False
    # The heaviest ten has at least s, and at least s+2 at e=38.
    return best[a,b,f] >= s+2*(e==38)
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(header)
kept=[r for r in rows if keep(r)]
out.writerows(kept)
for key in ['heavy10','min10','any10','max9']:
    edges=Counter(r[-1] for r in kept if r[0]==key)
    print(key,sum(edges.values()),sorted(edges.items()),file=sys.stderr)
