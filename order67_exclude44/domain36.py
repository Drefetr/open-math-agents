"""Publish remaining pivot choices after the regular proof and the degree screens."""
import csv,sys
from collections import Counter
with open('domain37.csv') as src:
    data=csv.reader(src)
    header=next(data)
    rows=list(data)
target=[r for r in rows if r[0]=='heavy10' and r[-1]=='36']
assert len(target)==336
counts={(int(r['max_degree']),int(r['profile_index'])):int(r['compatible_links'])
        for r in csv.DictReader(open('balance36.csv'))}
assert len(counts)==1008
drop=set()
for i,r in enumerate(target,1):
    if not (counts[7,i] or counts[8,i]):
        drop.add(tuple(r))
        print('Removed',i,r,file=sys.stderr)
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(header)
kept=[r for r in rows if tuple(r) not in drop]
out.writerows(kept)
print(Counter(r[0] for r in kept),file=sys.stderr)
