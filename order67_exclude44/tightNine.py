"""Exclude e <= 36 at a maximising nine when there are eight nines."""
from collections import defaultdict
from itertools import combinations, permutations

from endpoint44 import L, allroot, obstruction, families


def links():
    light = allroot(L[:7], 4)
    for a in L:
        if max(map(len, a)) > 4:
            continue
        n = len(a)
        target = sum(map(len, a)) // 2 - (8 if n == 8 else 12)
        if not 0 <= target <= n:
            continue
        forced = {x for x, h in enumerate(a) if len(h) == 4 and
                  (n == 8 or not obstruction(4, set(families(a, x, 4)), light))}
        for J in combinations(range(n), target):
            heavy = set(J)
            if not heavy >= forced:
                continue
            if n == 8 and any(len(h - heavy) > 1 for x, h in enumerate(a) if x not in heavy):
                continue
            yield tuple(tuple(sorted(h)) for h in a), heavy


# A flag (r,x,u) describes an ordered triangle, from its first corner r.
# At the second corner h the other two vertices occupy positions y and v.
A, H = zip(*links())
print('Initial marked links', len(A))
alive = set(range(len(A)))
by = defaultdict(list)
for r in alive:
    for x, N in enumerate(A[r]):
        by[len(A[r]) == 9, x in H[r], len(N), len(set(N) & H[r])].append((r, x))
D = {}
for r in alive:
    for x, N in enumerate(A[r]):
        opts = []
        for h, y in by[x in H[r], len(A[r]) == 9, len(N), len(set(N) & H[r])]:
            for P in permutations(A[h][y]):
                if all((u in H[r]) == (v in H[h]) for u, v in zip(N, P)):
                    opts.append((h, y, P))
        D[r, x] = opts

while alive:
    max8 = max((len(H[r]) for r in alive if len(A[r]) == 8), default=-1)
    max9 = max((len(H[r]) for r in alive if len(A[r]) == 9), default=-1)
    print('Links, matches, upper limits', len(alive), sum(map(len, D.values())), max8, max9)
    if 15 * max8 < 8 * (9 - max9):
        break
    forward, reverse = defaultdict(set), defaultdict(set)
    for (r, x), opts in D.items():
        for h, y, P in opts:
            for u, v in zip(A[r][x], P):
                forward[r, x, u].add((h, y, v))
                reverse[r, x, u].add((h, v, y))
    new = {}
    for (r, x), opts in D.items():
        if r in alive:
            # For every shared position, match the third corner simultaneously.
            new[r, x] = [
                (h, y, P) for h, y, P in opts if h in alive and
                all(not forward[r, u, x].isdisjoint(reverse[h, v, y])
                    for u, v in zip(A[r][x], P))
            ]
    remaining = {r for r in alive if all(new[r, x] for x in range(len(A[r])))}
    assert remaining != alive or D != new
    alive, D = remaining, new
assert not alive or 15 * max8 < 8 * (9 - max9)
