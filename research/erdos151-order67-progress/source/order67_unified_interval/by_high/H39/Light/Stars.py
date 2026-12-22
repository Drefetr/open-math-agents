"""All triangle-free nine-links with a fixed induced odd cycle."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement

if not __debug__:
    raise RuntimeError('Assertions required')


price = {2:(70,77,44), 3:(210,170,142,108), 4:(276,254,232,194,144)}


@cache
def test_mask(g,t):
    # Only masks potentially violating t + |L| <= 20 can matter.
    for L in range(512):
        if t+L.bit_count() <= 20:
            continue
        positions = [m for i,m in enumerate(g) if L>>i&1]
        if any(m.bit_count()>4 for m in positions):
            continue
        cost = sum(price[m.bit_count()][(m & ~L).bit_count()] for m in positions)
        assert 104*t + cost > 2168


def checks(edges):
    graph = [0]*9
    for a,b in edges:
        if graph[a] & graph[b]:
            return
        graph[a] |= 1<<b
        graph[b] |= 1<<a
    if min(x.bit_count() for x in graph)<2:
        return

    # First the full cut. Then find some position whose loss leaves a cut
    # missing at most one edge, by considering the very same partitions.
    witness = 0
    for side in range(256):
        miss = 0
        hits = [0]*9
        for a,b in edges:
            if not ((side>>a ^ side>>b) & 1):
                miss += 1
                hits[a] += 1
                hits[b] += 1
        if miss<2:
            return
        for i,c in enumerate(hits):
            if c>=miss-1:
                witness |= 1<<i
    assert witness and len(edges)<=16
    test_mask(tuple(graph),len(edges))
    return witness.bit_count()


def scan(c):
    cycle = [(i,(i+1)%c) for i in range(c)]
    ext = list(combinations(range(c,9),2))
    masks = [a for a in range(1<<c)
             if all((a>>i & a>>j & 1)==0 for i,j in cycle)]
    result = Counter()
    for contacts in combinations_with_replacement(masks,9-c):
        base = cycle + [(i,j) for j,m in enumerate(contacts,c)
                        for i in range(c) if m>>i&1]
        for f in range(1<<len(ext)):
            edges = base + [e for i,e in enumerate(ext) if f>>i&1]
            val = checks(edges)
            if val is not None:
                result[len(edges),val] += 1
    return sum(result.values()), min((x[1] for x in result),default=0), max((x[0] for x in result),default=0)


if __name__=='__main__':
    for c, expected in [(5,(1950,4,16)), (7,(42,8,13)), (9,(0,0,0))]:
        stats = scan(c)
        print('Odd cycle, links, minimum failed deletions, maximum edges', c, *stats)
        assert stats==expected
