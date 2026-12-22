"""Check J against all round-one labelled links from patterns.cpp."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
directory = Path(__file__).resolve().parent
links = []
with (directory / "links19.txt").open() as source:
    for line in source:
        n, *graph = map(int, line.split())
        assert len(graph) == n
        links.append(graph)
assert len(links) == 934

counts = Counter()
tested = 0
with Path(sys.argv[1]).open() as source:
    for line in source:
        i, n, t, heavy, tens, minimum = map(int, line.split())
        counts[n] += 1
        if n != 10:
            continue
        graph = links[i]
        assert len(graph) == 10 and 0 <= tens <= heavy < 1024
        for x, y, z in combinations([j for j in range(10) if tens >> j & 1], 3):
            side = (1 << x) | (1 << y) | (1 << z)
            tested += 1
            common = [u for u in range(10) if graph[u] & side == side]
            assert len(common) <= 2, (i, heavy, tens, side, common)
assert counts == {8: 8076, 9: 61428, 10: 93939}
print("Ten links", counts[10], "ten-neighbour triples", tested, "no J witness")
