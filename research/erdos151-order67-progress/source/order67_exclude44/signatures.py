"""Enumerate necessary numerical signatures only. No graph realisability claim."""
from collections import Counter
from csv import writer
import sys
sys.path.insert(0,'../order67_exchange45')
from link9 import links

def candidates(D):
    T=sorted({sum(map(len,a))//2 for a in links(D) if D==10 or max(map(len,a))<=4})
    for f in (range(1,14) if D==10 else [0]):
        for b in range(0,24-f,2):
            a=23-b-f
            B=b+2*f
            if not 8<=B<=26 or 21*b+41*f>559:continue
            # Each eight sees at least two non-eights. Heavy-heavy edges
            # use up the corresponding degree and neighbouring-weight budgets.
            if 2*a>9*b+10*f:continue
            for k in range(min(f-(D==10),D)+1):
                for j in range(min(b-(D==9),D-k)+1):
                    if D-j-k>a:continue
                    s=2*k+j
                    if s>11:continue
                    if D==9 and 2*a>9*b-2*s:continue
                    for t in T:
                        e=92+B//2-8*D-s+t
                        if D==9 and 2*e*b<41*b+b*b+184:continue
                        yield D,a,b,f,B,j,k,s,t,e

if __name__=='__main__':
    out=writer(sys.stdout,lineterminator='\n')
    out.writerow(['pivot','eights','nines','tens','excess','adj9','adj10','weight','link_edges','residual_edges'])
    for D in (9,10):
        a=list(candidates(D))
        print(D,len(a),sorted(Counter(r[-1] for r in a).items()),file=sys.stderr)
        out.writerows(a)
