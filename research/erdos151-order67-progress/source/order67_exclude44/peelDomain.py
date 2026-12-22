"""Necessary aggregate tests. Input order as in signatures.csv."""
from collections import Counter
from csv import reader,writer
from functools import lru_cache
import sys
@lru_cache(None)
def totals(pop,side):
    # (sum of internal degrees, internal weighted sum, internal heavy incidences)
    states={(0,0,0)}
    for w,count in enumerate(pop):
        lo,hi=(2,4+w) if side=='S' else (3,6+w)
        for _ in range(count):
            states={(n+d,x+w*d,y+(w>0)*d) for n,x,y in states for d in range(lo,hi+1)}
    out={}
    for n,x,y in states:out.setdefault(n,[]).append((x,y))
    return out
def test(row):
    D,a,b,f,B,j,k,s,t,e=row
    if D==9:return True
    if e==18:return False
    S=(10-j-k,j,k)
    R=(a-S[0],b-j,f-1-k)
    def capacity(p):return 11*sum(p)+p[0]
    def mass(p,offset):return sum(w*(offset+w)*p[w] for w in (1,2))
    def heavy(p,offset):return sum((offset+w)*p[w] for w in (1,2))
    for x,y in totals(S,'S').get(2*t,[]):
        for z,h in totals(R,'R').get(2*e,[]):
            if 20+x+mass(R,8)-z>capacity(S):continue
            if z+mass(S,7)-x>capacity(R):continue
            if h+heavy(S,7)-y<2*R[0]:continue
            if 10+y+heavy(R,8)-h<2*S[0]:continue
            return True
    return False
if __name__=='__main__':
    r=reader(open('signatures.csv'))
    out=writer(sys.stdout,lineterminator='\n')
    out.writerow(next(r))
    c=Counter()
    for line in r:
        row=tuple(map(int,line))
        if test(row):
            out.writerow(row)
            if row[0]==10:c[row[-1]]+=1
    print(sum(c.values()),sorted(c.items()),file=sys.stderr)
