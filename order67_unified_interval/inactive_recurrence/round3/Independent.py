"""Verify e<=22 by scoring independent sets. Standard Python, no solver.

The contact floors, triangle-free Ramsey bounds and t=665 row are inputs.
The search uses no data or output from Recurrence.cpp.
"""
from functools import cache
from itertools import combinations_with_replacement

if not __debug__:
    raise RuntimeError('Enable assertions')

FLOORS = ((7,12,15,19), (6,11,15,18), (6,10,14,17))
RAMSEY = (0,1,3,6,9,14,18,23,28)


def recurrence(B):
    # A vertex with q<=3 contacts scores 3-q. A large score is forbidden.
    floor = (0,)*5 + FLOORS[B]
    limit = tuple(3*i-minimum for i,minimum in enumerate(floor))

    def safe(seq,t,score):
        for j,v in enumerate(seq[:8-t],1):
            score += v
            if score>limit[t+j]:
                return False
        return True

    # Enumerate independent neighbourhoods by descending length.
    candidates = []
    for size in range(13,-1,-1):
        for row in combinations_with_replacement((3,2,1,0),size):
            if safe(row,0,0):
                candidates.append((tuple(row.count(i) for i in range(4)),row))

    @cache
    def moves(v,t,score):
        return [h for h,row in candidates if len(row)<=10+v and safe(row,t,score)]

    @cache
    def possible(p,t=0,score=0):
        if score>limit[t]:
            return False
        seq = [i for i in (3,2,1,0) for _ in range(p[i])]
        if safe(seq,t,score):
            return True
        for k in range(1,9-t):
            r = RAMSEY[k]
            if r<=len(seq) and score+sum(seq[r-k:r])>limit[t+k]:
                return False
        for v in (3,2,1,0):
            if not p[v]:
                continue
            q = list(p)
            q[v] -= 1
            # Take minimum degree in the v-class of the comparison graph.
            for h in moves(v,t,score):
                if 2*h[v]>p[v] or any(x>y for x,y in zip(h,q)):
                    continue
                if possible(tuple(y-x for x,y in zip(h,q)),t+1,score+v):
                    break
            else:
                return False
        return True

    def one_contact(p):
        # The three pending rows have no vertices of contact count >=4.
        # Use the actual ambient neighbourhood, with no class-degree test.
        assert p[2] and sum(p)==42
        q = list(p)
        q[2] -= 1
        for h,row in candidates:
            if not 5<=len(row)<=12 or 3*len(row)-sum(row)<12:
                continue
            if all(x<=y for x,y in zip(h,q)):
                rem = tuple(y-x for x,y in zip(h,q))
                if possible(rem,1,2):
                    return True
        return False

    return possible,one_contact


def verify():
    for B in range(3):
        possible,one_contact = recurrence(B)
        before = set()
        # R(3,5)=14 bounds the number with q<=1 by thirteen.
        # Use R(3,7)=23 for q<=2 if B<=1 and R(3,8)=28 otherwise.
        assert FLOORS[B][0]>5 and FLOORS[B][2+(B==2)]>2*(7+(B==2))
        for a in range(14):
            for b in range(14-a):
                for c in range((28 if B==2 else 23)-a-b):
                    # K >= 126 - (3a+2b+c) + (# vertices with q>=4).
                    excess = 3*a+2*b+c-25-2*B
                    if excess<0 or not possible((0,c,b,a)):
                        continue
                    for other in range(min(excess,42-a-b-c)+1):
                        d = 42-a-b-c-other
                        if possible((d,c,b,a)):
                            before.add((a,b,c,d,other))
        expected = {(0,11,7,24,0),(0,6,17,19,0),(0,5,19,18,0)} if B==2 else set()
        assert before==expected, (B,before)
        for a,b,c,d,other in sorted(before):
            assert not other and b+2*c+3*d<=97
            assert not one_contact((d,c,b,a))
        print('B',B,'K at most',101-2*B,'preliminary',len(before),'after diameter',0)

    # e>=24 and Z=e+2B<=30 with B>=3 force B=3 and e=24.
    # EightThree forces >=15 exterior vertices with at least three contacts.
    pairs = [(e,B) for e in range(24,31,2) for B in range(3,16) if e+2*B<=30]
    assert pairs==[(24,3)]
    for e,B in pairs:
        gap = 665*(e+2*B)+58*15-(25*715+42*55+8*25*B)
        assert gap>0
        print('B',B,'e',e,'price gap',gap)
    print('Verified e <= 22')


if __name__=='__main__':
    verify()
