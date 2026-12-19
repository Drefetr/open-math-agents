"""Independent score recurrence and exact catalogue check. No graph solver."""
import csv
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise RuntimeError('Checks require assertions')
ramsey = (0, 1, 3, 6, 9, 14, 18, 23, 28)


def recurrence(B):
    # Score = 3 minus q, using only q<=3. Larger scores make an independent set cheaper.
    cap = (0, 3, 6, 9, 12, 8+B, 7, 7+B, 6)
    def ok(seq, t, score):
        for i, x in enumerate(seq[:8-t], 1):
            score += x
            if score > cap[t+i]:
                return False
        return True

    seqs = []
    for size in range(13, -1, -1):
        for row in combinations_with_replacement((3,2,1,0), size):
            if ok(row,0,0):
                seqs.append((tuple(row.count(v) for v in range(4)),row))

    @cache
    def moves(v,t,score):
        return [h for h,row in seqs if len(row)<=10+v and ok(row,t,score)]

    @cache
    def possible(p,t=0,score=0):
        if score>cap[t]:
            return False
        seq = [i for i in (3,2,1,0) for _ in range(p[i])]
        if ok(seq,t,score):
            return True
        for k in range(1,9-t):
            r=ramsey[k]
            if r<=len(seq) and score+sum(seq[r-k:r])>cap[t+k]:
                return False
        for i in (3,2,1,0):
            if not p[i]:
                continue
            q=list(p)
            q[i]-=1
            for h in moves(i,t,score):
                if 2*h[i]>p[i] or any(x>y for x,y in zip(h,q)):
                    continue
                if possible(tuple(y-x for x,y in zip(h,q)), t+1, score+i):
                    break
            else:
                return False
        return True
    return possible


def replay():
    rows=set()
    for B in (0,1):
        possible=recurrence(B)
        # Choose counts in order of decreasing score. Thirteen is enough
        # for scores >=2, since an independent five then scores >=10.
        for a in range(14):
            for b in range(14-a):
                for c in range(28-a-b):
                    n=a+b+c
                    if 3*a+2*b+c<25+2*B or not possible((0,c,b,a)):
                        continue
                    for other in range(3*a+2*b+c-25-2*B+1):
                        d=42-n-other
                        if d<0 or (B==0 and 3*d>25*(27-n)) or (n==27 and d):
                            continue
                        if possible((d,c,b,a)):
                            K=126-3*a-2*b-c+other
                            assert K>=100-2*B
                            rows.add((B,a,b,c,d,other,K))
        print('B',B,'populations',sum(r[0]==B for r in rows),flush=True)
    with Path(__file__).with_name('Contact.csv').open() as f:
        table=list(csv.reader(f))[1:]
        assert len(table)==len(rows)==9 and rows=={tuple(map(int,r)) for r in table}


if __name__=='__main__':
    replay()
