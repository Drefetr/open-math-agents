"""Project the residual exclusions back onto the prior numerical profiles."""
import csv,sys
from collections import Counter

def overlap():
    for line in open('denseLast.txt'):
        e,cap,*r=map(int,line.split())
        assert e==40 and len(r)==12
        assert any(r[i]==r[j] and r[i].bit_count()==8 and not (r[i]>>j&1)
                   for i in range(12) for j in range(i))
def project():
    overlap()
    allowed=set()
    for line in list(open('endpoint44.txt'))[1:-1]:
        _,t,*heavy=map(int,line.split())
        allowed.update((t,s) for s in range(len(heavy),10))
    data=csv.reader(open('peelDomain.csv'))
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(next(data))
    stats=Counter()
    for line in data:
        D,a,b,f,B,j,k,s,t,e=map(int,line)
        if D==10:
            if not 26<=e<=39:continue
        else:
            if (t,s) not in allowed:continue
        stats[D,e]+=1
        out.writerow(line)
    for d in (9,10):
        counts=[(e,v) for (p,e),v in sorted(stats.items()) if p==d]
        print(d,sum(v for _,v in counts),counts,file=sys.stderr)
if __name__=='__main__':project()
