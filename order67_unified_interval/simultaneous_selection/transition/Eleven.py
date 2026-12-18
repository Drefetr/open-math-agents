"""Extension of SmallCut to eleven positions at r<=9."""
from collections import Counter
from functools import reduce
from itertools import combinations
import SmallCut as S

original=S.excluded

def extra(A,E,pairs,signs,pinned):
    answer=original(A,E,pairs,signs,pinned)
    if answer:
        return answer
    n=len(E)
    bad=(1<<(1<<n))-1
    for s in signs:
        t=0
        for i,P in enumerate(pairs):
            for u,v in P:
                if u<0 or not (s>>u ^ s>>v)&1:
                    t |= S.block(n,i,s>>v&1)
        bad &= t
    for i in range(n):
        if not bad & (bad>>(1<<i)) & S.block(n,i,0):
            return 'pair'
    if not pinned:
        return None
    def red(I):
        return not bad & reduce(int.__and__,(S.block(n,i,0) for i in I))
    N=[{u for e in E if x in e for u in e if u!=x} for x in range(len(A))]
    if len(N[0])<3:
        return None
    for x in {0}|N[0]:
        if red(i for i,e in enumerate(E) if x in e):
            return 'star'
    for y in range(1,len(A)):
        U=N[0]&N[y]
        if any(A[0]&A[y]&A[z] for z in U):
            if red(i for i,(a,b) in enumerate(E) if (a in (0,y) and b in U)
                                                     or (b in (0,y) and a in U)):
                return 'head'
    return None

def verify():
    S.excluded=extra
    for pinned,limit in [(0,11),(1,6)]:
        B=list(S.boards(limit,not pinned))[-1][1]
        C=Counter()
        for board in B:
            for A in ([(q,)+board for q in range(1,1<<max(board).bit_length())] if pinned else [board]):
                T=S.transpose(A)
                if max(t.bit_count() for t in T)>5:
                    continue
                if not pinned:
                    if sum(t.bit_count()**2//4 for t in T)<=len(A):
                        continue
                    if any(row.bit_count()>1 and sum(T[j].bit_count()>1 for j in S.indices(row))<=1
                           for row in A):
                        continue
                for E in S.exterior(A,pinned):
                    if not pinned:
                        # Swaps of identical rows do not affect the board.
                        if any(sorted(tuple(sorted(s if q==t else t if q==s else q for q in e))
                                      for e in E)<list(E)
                               for s,t in combinations(range(len(A)),2) if A[s]==A[t]):
                            continue
                    C.update(S.overlaps(A,E,pinned))
        print('pinned' if pinned else 'free',limit,len(B),dict(C),flush=True)
    S.excluded=original

if __name__=='__main__':
    verify()
