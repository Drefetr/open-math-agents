"""Propagate the 35 and 34 boundaries and safe ten-set bounds."""
import csv
import sys
from collections import Counter
from contactDomain import solve


def keep(r):
    name,D,a,b,f,B,j,k,s,t,e=r
    if D==9:
        return True
    assert D==10
    if s>10 or (s==10 and (j!=10 or k!=0 or t>16)):
        return False
    if name=='heavy10' and e>=34:
        return False
    if e==35 and (b-j)+(f-1-k)==0:
        return False
    return True

if __name__=='__main__':
    with open('domainTriangleNine.csv') as source:
        data=csv.reader(source)
        header=next(data)
        rows=[(choice,*map(int,r)) for choice,*r in data]
    for e in range(28,36):
        tests=[40+r[-3]-2*r[-2] for r in rows if r[0]=='heavy10' and r[-1]==e]
        assert tests and max(tests)==82-2*e
    assert max(40+r[-3]-2*r[-2] for r in rows if r[0]=='any10' and r[-1]==34)==20
    final=solve([r for r in rows if keep(r)])
    for key in ['heavy10','min10','any10','max9']:
        group=[r for r in final if r[0]==key]
        print(key,len(group),sorted(Counter(r[-1] for r in group).items()),file=sys.stderr)
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(header)
    w.writerows(final)
