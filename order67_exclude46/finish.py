"""Exact finite checks after core_check.cpp. Run with Python 3.10+."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def graph(n, code):
    assert 0 <= code < 1 << (n*(n-1)//2)
    a = [set() for _ in range(n)]
    for j in range(n):
        for i in range(j):
            if code >> (j*(j-1)//2 + i) & 1:
                a[i].add(j)
                a[j].add(i)
    return a


def graph6(line):
    n = ord(line[0])-63
    code = sum(((ord(line[1+i//6])-63) >> (5-i%6) & 1) << i
               for i in range(n*(n-1)//2))
    return graph(n, code)


def edges(a):
    return sum(map(len, a))//2


def tf(a, vertices):
    return all(not (a[i] & a[j] & vertices)
               for i in vertices for j in a[i] & vertices)


def near(a):
    # Complementing a cut gives the same number of internal edges.
    for m in range(1 << (len(a)-1)):
        if sum(1 for i,row in enumerate(a) for j in row
               if i<j and ((m>>i)^(m>>j))&1 == 0) <= 1:
            return True
    return False


def signature(a, vertices):
    # An isomorphism invariant suffices. Collisions only relax the upper bound.
    d = {i:len(a[i] & vertices) for i in vertices}
    return tuple(sorted((d[i],tuple(sorted(d[j] for j in a[i] & vertices)))
                        for i in vertices))


def link_table():
    small = list(map(graph6, Path('links7.g6').read_text().splitlines()))
    assert len(small)==107 and all(len(a)==7 and near(a) for a in small)
    links = list(map(graph6, Path('links9.g6').read_text().splitlines()))
    assert len(links)==1897 and all(len(a)==9 and tf(a,set(range(9))) for a in links)
    good = [a for a in links if min(map(len,a))>=2 and not near(a)]
    assert len(good)==61 and max(map(edges,good))==16
    assert max(len(row) for a in good for row in a)==5
    table = defaultdict(int)
    for a in good:
        for n in range(10):
            for sub in combinations(range(9),n):
                key = signature(a,set(sub))
                table[key] = max(table[key],edges(a))
    return table


def check_ten():
    codes = [int(line.split()[0]) for line in Path('residual10.txt').read_text().splitlines()]
    assert codes == [8761731430856]
    a = graph(10,codes[0])
    # Join of {7,8,9} and K3,3 on {0,1,2},{4,5,6} with 0--5 subdivided by 3.
    for i,j in combinations(range(10),2):
        wanted = (i<7<=j or (i<3 and 4<=j<=6 and (i,j)!=(0,5))
                  or (i,j) in [(0,3),(3,5)])
        assert (j in a[i]) == wanted


def cover_contradiction(a, forced):
    # Every forced quartet containing x must be covered by one of at most
    # 9-deg_R(x) triangle-free rows of size <=6 containing x.
    for x in range(11):
        needs = [m for m in forced if (m>>x)&1]
        if not needs:
            continue
        options = set()
        for k in (4,5,6):
            for sub in combinations(range(11), k):
                if x not in sub or not tf(a,set(sub)):
                    continue
                row = sum(1<<v for v in sub)
                options.add(sum(1<<j for j,f in enumerate(needs) if not f & ~row))

        @lru_cache(None)
        def minimum(s):
            if not s:
                return 0
            return 1+min((minimum(s & ~m) for m in options if m & (s & -s)),default=100)

        cost = minimum((1<<len(needs))-1)
        if cost > 9-len(a[x]):
            print("Quartet cover at vertex",x,"needs",cost,"available",9-len(a[x]))
            return True
    return False


def possible(a, table, maximum=True, fixed=None):
    # b counts degree-nine vertices, s counts those adjacent to the root.
    # H is the set of degree-nine vertices inside R.
    e = edges(a)
    for b in range(2,21,2):
        for s in range(10):
            if fixed is not None and (b,s)!=fixed:
                continue
            if not 0 <= b-1-s <= 11 or e>12+b//2+16-s:
                continue
            if maximum and b*(9-s)>8*(21-b):
                continue
            for sub in combinations(range(11),b-1-s):
                H = set(sub)
                if any(not a[i] for i in H):
                    continue
                if any(len(a[i])>8 for i in set(range(11))-H):
                    continue
                if maximum and any(len(a[i]&H)>s for i in H):
                    continue
                if table is not None and any(
                    12+b//2+table[signature(a,a[i])]-len(a[i]&H)<30 for i in H):
                    continue
                yield b,s,sub


def finish():
    check_ten()
    table = link_table()
    rows = {}
    for line in Path('residual11.txt').read_text().splitlines():
        code,*forced = map(int,line.split())
        assert code not in rows
        a = graph(11,code)
        if edges(a)<30:
            assert cover_contradiction(a, forced)
            continue
        rows[code] = a
    # Any degree-nine root leaves at least 30 edges. Only one order-11 graph
    # at exactly 30 edges remains. This is needed also for nonmaximising roots.
    last = 8624533838211272
    assert [k for k,a in rows.items() if edges(a)==30] == [last]
    for k,a in rows.items():
        if k!=last:
            assert not list(possible(a,None))
    a = rows[last]
    assert list(possible(a,table)) == [(10,3,(0,1,2,5,7,8))]
    H = {0,1,2,5,7,8}
    y = 1
    assert y in H and len(a[y]&H)==2 and table[signature(a,a[y])]==15
    # Thus s_y >= 2 and e(R_y) <= 12+5+15-s_y <= 30.
    # Equality forces s_y=2 and R_y is the same 30-edge graph.
    assert not list(possible(a,table,maximum=False,fixed=(10,2)))
    print("No critical core under the stated hypotheses.")


if __name__=='__main__':
    finish()
