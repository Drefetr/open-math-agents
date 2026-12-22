"""Exclude one entire displayed X=80 refinement, including all rich counts."""
from functools import lru_cache


@lru_cache(None)
def active(n,b,t):
    if not 0 <= t <= b <= 5*n:
        return 10000
    if not n:
        return 0
    return min(i*j+active(n-1,b-i,t-j) for i in range(6) for j in range(i+1))


def pure(bonus):
    # Key by total contacts, loss against the all-zero-contact bonus,
    # and whether every positive type has d=12.
    dp = {(0,0,True):0}
    for d in [11]*7+[12]*22:
        new = {}
        for (used,cost,regular),gain in dp.items():
            for p in range(18-d):
                key = (used+p,cost+bonus*(p>0)+2*p*(d==11),
                       regular and (not p or d==12))
                clip = max(0,8*p-(37 if d==11 else 26))
                val = gain+2*(d-9)*p-2*clip
                new[key] = max(new.get(key,-10000),val)
        dp = new
    return dp


def verify(read, KEY):
    key = (39,26,16,28,16,1)
    rows = [row[6:] for row in read('round3/v3/Joint3.csv.gz',KEY+
        ' X P B C N m u t aa rich m5 m6 m7 sI cAI mII mIH mHH c W loss') if row[:6]==key]
    assert rows == [(80,29,29,22,0,10,0,4,7,27,1,0,9,0,0,0,20,18,12,1344,1)]
    # Check all pure contact counts, irrespective of the printed minimum 27.
    base = 11*16+6+6*12+2*12-6*26+16*7
    assert base == 234
    possible = set(range(21,89))
    for bonus in (15,12):
        if bonus == 12:
            assert min(possible) == 86
            assert 440-2*(12*5+7)-12-2*(88-86) > 11*26
        left = []
        for (t,cost,regular),gain in pure(bonus).items():
            if t not in possible or gain < base + 4*(88-t):
                continue
            top = 16*t-87+29*bonus-cost-1064
            if active(26,102,t) <= top:
                left.append((t,cost,regular,gain,top))
        possible = {v[0] for v in left}
        print('Sample bonus',bonus,'remaining contact totals',sorted(possible))
    print("Sample final projection",left)
    assert left == [(88,264,True,264,341)]
    # Every active contact is now on one of the 22 twelves. Sum the raw bound
    # 8*88-26*22, then add the induced excess of the active anchors.
    assert 6*88-2*(8*88-26*22+5*88-341-4*12) < base
