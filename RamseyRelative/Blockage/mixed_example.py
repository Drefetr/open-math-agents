"""Replay the mixed-star examples in MixedExample.md using only Python 3.10+."""
from itertools import combinations

# The larger bare neighbours of vertices 0,...,n-1, excluding all edges at p,v.
ROWS = {
    6: [(5,12,14), (5,7,10,15), (8,11,16), (9,11,13,17),
        (6,11,14,15,16,17), (16,18,19), (9,10,13,19),
        (13,14,16,17,19), (12,14,17,19), (14,15,16,18),
        (12,14,17), (18,19), (15,16), (15,18)],
    7: [(7,12,16,17,21), (4,9,12,18), (10,11,19), (5,6,10,15,20),
        (11,13,17,19,21), (8,9,13,18,19,22), (16,19,21,23),
        (8,9,13,18,19), (14,21,23), (17,20,21,23), (13,17,18,21,22),
        (18,20,23), (15,19,20,22,23), (15,20,23), (15,17,19,22),
        (18,21), (18,20,22)]
}
MIXED = {6:(0,3,4,10,18,19), 7:(1,2,6,13,14)}
ROW_FAILURE = {6:(10,(6,12,14,17,18)), 7:(6,(8,9,11,13,19,22))}
RED_PAIR = {6:((5,9),(0,20)), 7:((6,11,12),(0,1,24))}
# Blue maxima followed by blue b-sets missing the mixed star, used in the proof.
WITNESSES = {
    6: [(0,3,10,15,16,18,19), (1,2,12,14,17,18,19),
        (2,5,12,13,14,17), (2,5,6,14,15,17),
        (1,11,13,14,16,17), (6,11,14,15,16,17)],
    7: [(1,2,7,17,20,21,22,23), (1,2,6,8,15,17,20,22),
        (0,3,8,9,13,18,19,22)]
}
EXPECTED = {
    6:[(2394,21,221,686,223), (2461,31,250,73,1)],
    7:[(7439,32,402,636,84), (7419,35,397,324,1)]
}


def mask(indices):
    return sum(1<<i for i in indices)


def graph(size,edges):
    h=[0]*size
    for i,j in edges:
        assert i<j<size
        h[i] |= 1<<j
        h[j] |= 1<<i
    return h


def independent(h,end):
    sets=[0]
    for i in range(end):
        sets += [s|(1<<i) for s in sets if not s&h[i]]
    return sets


def verify(b):
    n=len(ROWS[b])
    p=n+b
    v=p+1
    E=mask(range(n,p))
    bare={(i,j) for i,row in enumerate(ROWS[b]) for j in row}
    bare.update((i,p) for i in range(n,p))
    bare.add((p,v))
    marked=[{(0,3),(1,2),(0,v),(1,v)}, {(0,2),(1,3),(2,v),(3,v)}]
    host=bare | marked[0] | marked[1]
    tri=[t for t in combinations(range(v+1),3) if set(combinations(t,2)) <= host]
    assert tri==[(i,j,v) for i in (0,1) for j in (2,3)]
    assert {e for t in tri for e in combinations(t,2)} == host-bare
    tri=list(map(mask,tri))
    safe=[s for s in independent(graph(v+1,bare),v+1) if all(s&t!=t for t in tri)]
    assert max(map(int.bit_count,safe))==b+1 and E|1<<v in safe
    print('b',b,'safe sets',len(safe),'at cap',sum(s.bit_count()==b+1 for s in safe))

    for i,colour in enumerate(('red','blue')):
        h=graph(v+1,bare|marked[i])
        assert all(not h[x]&h[y] for x,y in bare|marked[i])
        assert h[v].bit_count()==3 and min(x.bit_count() for x in h[:v])>=4
        sets=independent(h,v)
        assert max(map(int.bit_count,sets))==b+1
        top=[s for s in sets if s.bit_count()==b+1]
        near=[s for s in sets if s.bit_count()==b]
        stars=[s for s in sets if all(s&t for t in top)]
        free=[s for s in stars if not s>>p]
        counts=(len(sets),len(top),len(near),len(stars),len(free))
        assert counts==EXPECTED[b][i]
        print(colour,'independent, top, near, stars, stars missing p',counts)
        if colour=='red':
            x,y=map(mask,RED_PAIR[b])
            assert x in stars and y in stars and not x&y
            continue
        y=mask(MIXED[b])
        assert free==[y] and y&3 and y&12
        for w in map(mask,WITNESSES[b]):
            assert w in top or (w in near and not y&w)
        assert E in near
        for s in stars:
            if s!=y:
                assert s>>p and not s&E
            assert y&s and any(not t&(s|y) for t in near)
        for x in (j for j in range(4) if y>>j&1):
            private=[t for t in top if t&y==1<<x]
            assert len(private)==1
            print('private at',x,tuple(j for j in range(v) if private[0]>>j&1))
        P=mask(range(4,p))
        other=[h[j]&P for j in range(4) if not y>>j&1]
        movable=[x for x in MIXED[b] if x>=4 and any(not h[x]&row for row in other)]
        single,witness=ROW_FAILURE[b]
        assert movable==[single]
        s=mask(witness)
        assert s in sets and s.bit_count()==b-1 and not s&~P and s&y
        assert not s&mask(movable) and all(not s&row for row in other)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for b in ROWS:
        verify(b)
