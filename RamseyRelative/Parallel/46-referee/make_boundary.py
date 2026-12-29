"""Regenerate the order-seven extension witnesses on stdout. No verifier imports."""
from itertools import combinations, combinations_with_replacement, permutations
import json

V = range(7)
E = list(combinations(V, 2))
pair = {frozenset(e): 1 << i for i, e in enumerate(E)}
power = [frozenset(x for x in V if m >> x & 1) for m in range(128)]
relabel = [tuple(pair[frozenset((p[x], p[y]))] for x, y in E) for p in permutations(V)]


def graphs(i=0, old=(), nb=(0,)*7):
    if i == len(E):
        yield old
        return
    yield from graphs(i+1, old, nb)
    a, b = E[i]
    if not nb[a] & nb[b]:
        update = list(nb)
        update[a] |= 1 << b
        update[b] |= 1 << a
        yield from graphs(i+1, old+(i,), tuple(update))


def extend(sets):
    tops = [t for t in sets if len(t) == 4]
    rows = [r for r in sets if all(r & t for t in tops)]
    for abc in combinations_with_replacement(rows, 3):
        edges = [i for i, (a,b) in enumerate(combinations(abc, 2)) if not a & b]
        # Try all possible subgraphs of the allowed pairs, largest first.
        for size in reversed(range(min(2, len(edges))+1)):
            for chosen in combinations(edges, size):
                if any(all(abc[j].isdisjoint(t) for j in indices) and
                       not any(i in chosen and set(e) <= set(indices)
                               for i, e in enumerate(combinations(range(3), 2)))
                       for n in (2, 3) for indices in combinations(range(3), n)
                       for t in sets if len(t) == 5-n):
                    continue
                return [sum(1 << x for x in r) for r in abc]+[sum(1 << x for x in chosen)]


seen = set()
proof = {}
for old in graphs():
    mask = sum(1 << i for i in old)
    if mask in seen:
        continue
    seen.update(sum(p[i] for i in old) for p in relabel)
    sets = [r for r in power if not any(set(E[i]) <= r for i in old)]
    if max(map(len, sets)) <= 4:
        proof[mask] = extend(sets)
print('{')
print(',\n'.join(f'"{k}": {json.dumps(v)}' for k,v in sorted(proof.items())))
print('}')
