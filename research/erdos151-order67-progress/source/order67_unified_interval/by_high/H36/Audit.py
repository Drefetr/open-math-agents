"""Alternative enumeration and marginal-cost replay of the H36 boundary cut."""
import csv
import gzip
import hashlib
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement

import boundary as b

if not __debug__:
    raise RuntimeError("Enable assertions")


@cache
def reverse(r,m,c):
    """Start from S,T, then split each internal edge count."""
    n = r+m
    floor = b.peel.floor(n,r,c)
    total = b.peel.dense_cap(n,c)
    if floor > 2*(total+c):
        return frozenset()
    def compatible(S,T):
        internal = (S+T-c)//2
        for ii in range(min(internal,r*r//3)+1):
            ci = S-2*ii
            if ci < 0 or ci+S < b.peel.floor(r,r,ci):
                continue
            if ii > b.peel.dense_cap(r,ci):
                continue
            for mm in range(min(internal-ii,m*m//3)+1):
                cm = T-2*mm
                if m and cm < 3*m+2:
                    continue
                if cm+T < b.peel.floor(m,0,cm) or mm > b.peel.dense_cap(m,cm):
                    continue
                im = internal-ii-mm
                if im <= min(ci,cm,r*m):
                    assert (ci-im)+(cm-im) == c
                    return True
        return False
    return frozenset((S,T) for S in range(5*r,13*r+1) for T in range(5*m,7*m+1)
                     if 0 <= S+T-c <= 2*total and (S+T-c)%2 == 0
                     and S+T+c >= floor and compatible(S,T))


@cache
def prefix(a,j,wa):
    def ok(weights):
        for i,w in enumerate(weights):
            outer = a-27-j+1
            live = a-i-outer
            if wa > 2*sum(weights[:i])+outer*weights[0]+live*w:
                return False
        return True
    return min((sum(p) for p in combinations_with_replacement(range(8,19),j)
                if ok(p[::-1])), default=999)


@cache
def slopes(j):
    n = 67-j
    f = tuple(2*(d*d+b.rows.F12[n-d-42])-n*d for d in range(14))
    g = tuple(min(f[i]+f[w-i] for i in range(max(0,w-13), min(w,13)+1))
              for w in range(27))
    return g[0],tuple(g[w+1]-g[w] for w in range(26))


@cache
def fill(a,j,wa,X,m,S,T):
    r = 31-a
    y = 36-m
    loss = prefix(a,j,wa)
    assert loss == b.deleted(a,j,wa)
    if loss == 999:
        return (1,1)
    # Fill integer width units by lowest marginal cost. The class quotas
    # are upper caps. No class is preferentially assigned the losses.
    n = 67-j
    start, unit = slopes(j)
    mass = (a-j,r,m,y)
    quota = [wa-loss-8*j, S+2*min(5*r,13*r-S), 26*m-T,18*y+2*X]
    target = sum(quota)-loss+8*j
    used = 0
    value = n*start
    answers = {}
    for price in unit:
        slots = sum(min(q,count) for q,count in zip(quota,mass))
        for t in (target,target-2):
            if used <= t <= used+slots:
                answers[t] = value+(t-used)*price
        value += slots*price
        used += slots
        if len(answers)==2:
            break
        quota = [max(0,q-count) for q,count in zip(quota,mass)]
    return answers[target], answers[target-2]


def audit():
    b.verify_inputs()
    from Inputs import check
    base=check()
    with gzip.open(base,'rt') as f:
        rows = [tuple(map(int,row[:7])) for row in csv.reader(f) if row[0]=='36']
    assert len(rows)==1687
    seen = set()
    counts = Counter()
    limits = []
    for H,a,E,D,e,j,mask in rows:
        r = 31-a
        good = 0
        for X in range(mask.bit_length()):
            if not (mask>>X)&1:
                continue
            for m in range(37-(X+3)//4):
                for c in range(D-e+1):
                    if (r,m,c) not in seen:
                        assert set(b.boundary_tables(r,m,c)) == reverse(r,m,c)
                        seen.add((r,m,c))
                    hits = 0
                    for S,T in reverse(r,m,c):
                        wa = 18*a-2*D+e+c
                        val = fill(a,j,wa,X,m,S,T)
                        assert val == b.score(a,wa,j,X,m,S,T)
                        # Sum the bare and marked incidences before reducing mod 2.
                        p = (5*a-D+8*a+e+c+S+min(5*r,13*r-S)+13*m+9*(36-m)+X)%2
                        assert b.allows_st(a,E,D,e,j,X,m,c,S,T) == (val[p] <= 0)
                        hits += int(val[p] <= 0)
                        if a == 27:
                            limits.append(val[p])
                    counts['tuples'] += len(reverse(r,m,c))
                    counts['passing'] += hits
                    assert b.allows(a,E,D,e,j,X,m,c) == bool(hits)
                    if hits:
                        good |= 1<<X
        counts[a,'records'] += int(bool(good))
        counts[a,'pairs'] += good.bit_count()
    assert len(limits)==13 and min(limits)==1082
    print("Boundary domains",len(seen),"tuples",counts['tuples'],"passing",counts['passing'])
    result = [(a,counts[a,'records'],counts[a,'pairs']) for a in range(27,32)]
    print("Retained (active count, records, record/X pairs)",result)
    assert result == [(27,0,0),(28,140,687),(29,188,750),(30,383,1823),(31,859,5457)]


if __name__ == '__main__':
    audit()
