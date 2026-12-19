"""All four-edge shapes and positions of the unique degree-12 centre."""
import csv
import sys
from itertools import combinations, permutations
from math import comb
from Pure import P

# Order as in Restore.cpp. Edge 01 is common to every entry.
SHAPES = [
    ('C4', '12 23 30'), ('P5', '12 23 34'), ('K1,4', '02 03 04'),
    ('subdivided claw', '02 03 34'), ('P4+K2', '12 23 45'),
    ('claw+K2', '02 03 45'), ('2P3', '02 34 35'),
    ('P3+2K2', '02 34 56'), ('4K2', '23 45 67')
]


def main():
    seen = set()
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('kind shape edges wedges double_blocks representative orbit_size b d_min d_max min_charge'.split())
    for kind,(name,tail) in enumerate(SHAPES,4):
        word = '01 '+tail
        edges = frozenset(tuple(sorted(map(int,e))) for e in word.split())
        n = max(max(e) for e in edges)+1
        images, aut = set(), []
        for p in permutations(range(n)):
            image = frozenset(tuple(sorted((p[a],p[b]))) for a,b in edges)
            images.add(image)
            if image == edges:
                aut.append(p)
        assert images.isdisjoint(seen)
        seen.update(images)
        b = [sum(i in e for e in edges) for i in range(n)]+[0]
        wedges = 0
        for i in range(n):
            for a,c in combinations([j for j in range(n) if tuple(sorted((i,j))) in edges],2):
                wedges += 1
                assert 8+b[i]+8+b[a]+8+b[c]-25 >= 3
        assert wedges==sum(comb(t,2) for t in b)
        orbits = [{p[i] for p in aut} for i in range(n)]
        orbits.append(set(range(n,25)))
        total = 0
        for v,orbit in enumerate(orbits):
            if v!=min(orbit):
                continue
            total += len(orbit)
            price = min(2*d-P[d] for d in range(8+b[v],13))
            assert price>=15
            out.writerow([kind,name,word,wedges,0,v if v<n else 'outside',
                          len(orbit),b[v],8+b[v],12,price])
        assert total==25

    # Direct labelled enumeration. The nonisolated support has order 4..8.
    all_graphs = set()
    for n in range(4,9):
        for edges in combinations(combinations(range(n),2),4):
            if len({x for e in edges for x in e})<n:
                continue
            if any((a,b) in edges and (a,c) in edges and (b,c) in edges
                   for a,b,c in combinations(range(n),3)):
                continue
            all_graphs.add(frozenset(edges))
    assert seen==all_graphs


if __name__=='__main__':
    main()
