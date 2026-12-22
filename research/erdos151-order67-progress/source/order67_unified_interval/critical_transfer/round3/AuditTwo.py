# Adapted from pure_neighbourhoods/round3/CheckContact.py at 48cb507.
"""Independent score recurrence and exact catalogue check. No graph solver."""
import csv
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise RuntimeError('Checks require assertions')
ramsey = (0, 1, 3, 6, 9, 14, 18, 23, 28)


def recurrence():
    # Score = 3 minus q, using only q<=3. Larger scores make an independent set cheaper.
    cap = (0, 3, 6, 9, 12, 10, 8, 7, 7)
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
    return possible, moves


def audit():
    total = left = few = 0
    output = set()
    possible, moves = recurrence()
    for a in range(28):
        for b in range(28-a):
            for c in range(28-a-b):
                n = a+b+c
                for extra in range(1+min(42-n, 3*a+2*b+c-29)):
                    total += 1
                    d = 42-n-extra
                    p = d, c, b, a
                    if not possible((0, c, b, a)) or not possible(p):
                        continue
                    left += 1
                    if n <= 22:
                        continue
                    few += 1
                    assert a == 0 and 5 <= b <= 7
                    # At any score-two vertex check both residual tests.
                    for h in moves(2, 0, 0):
                        q = tuple(x-y-(i == 2) for i, (x, y) in enumerate(zip(p, h)))
                        if min(q) >= 0 and possible(q, 1, 2) and possible(q):
                            output.add((a, b, c, d, extra, h[2], h[1], h[0]))
    assert (total, left, few) == (43426, 57, 4)
    with Path(__file__).with_name('Two.csv').open() as f:
        rows = list(csv.reader(f))[1:]
        assert len(rows) == len(output) == 21
        assert output == {tuple(map(int, r)) for r in rows}
    for a, b, c, d, extra, i, j, k in output:
        if b == 7:
            assert not i or i >= 4
        elif b == 6:
            assert not i or (i >= 3 and j <= 2)
        else:
            assert (b, c, d, i, j, k) == (5, 19, 18, 2, 4, 0)
    print('Two bare edges', total, left, few, 'neighbourhoods', len(rows))
    source = Path(__file__).resolve().parents[2]/'pure_neighbourhoods'/'round3'
    with (source/'Contact.csv').open() as f:
        rows = list(csv.DictReader(f))
        assert len(rows) == 9
        assert max(int(r['q3'])+int(r['q4plus']) for r in rows) == 19
    print('Removed all nine B<=1 rows by Seven')


if __name__ == '__main__':
    audit()
