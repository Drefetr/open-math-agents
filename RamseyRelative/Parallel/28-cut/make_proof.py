"""Emit the 60-vertex base proof to stdout. The checker is independent."""
from itertools import combinations
import json
import sys
from textwrap import wrap

raw = json.load(sys.stdin)
edges = set(map(tuple, raw['edges']))
triangles = [set(t) for t in combinations(range(60), 3)
             if set(combinations(t, 2)) <= edges]
bare = edges - {(x, y) for x, y, _ in raw["sign"]}
data = bytearray()


def prove(pool, k, conflicts):
    assert k > 0
    adj = {i: set() for i in pool}
    for i, j in conflicts:
        if i in pool and j in pool:
            adj[i].add(j)
            adj[j].add(i)
    unused = pool.copy()
    matching = []

    def score(i):
        return len(unused & adj[i]), i

    while unused and len(pool)-len(matching) >= k:
        x = min(unused, key=score)
        unused.remove(x)
        if unused & adj[x]:
            y = min(unused & adj[x], key=score)
            unused.remove(y)
            matching.append(sorted([x, y]))
    if len(pool)-len(matching) < k:
        data.append(255)
        for a, b in matching:
            data.extend([a, b])
        return
    x = max(pool, key=lambda i: (len(adj[i]), i))
    data.append(x)
    prove(pool-{x}, k, conflicts)
    new = {tuple(sorted(t-{x})) for t in triangles if x in t}
    prove(pool-{x}-adj[x], k-1, conflicts | new)


prove(set(range(60)), 23, bare)
print('\n'.join(wrap(data.hex(), 100)))
