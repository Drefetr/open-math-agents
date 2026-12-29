"""Produce witnesses for the fixed 13-point calculation. No large host input."""
from itertools import combinations, combinations_with_replacement
import json


def mask(s):
    return sum(1 << x for x in s)


def edges(s):
    return {(i, j) for i, j in combinations(sorted(s), 2)
            if j - i in (1, 5, 8, 12)}


def subsets(bound):
    for k in range(bound + 1):
        for t in combinations(range(13), k):
            yield set(t)


def make():
    s = {1, 5, 8, 12}
    tops = [t for t in subsets(4) if len(t) == 4 and not edges(t)]
    outer = [t for t in tops if 0 not in t]
    inner = [t for t in tops if 0 in t]
    single = [t for t in outer if len(t & s) == 1]
    supports = []
    rejected = []
    for x in subsets(13):
        if len(edges(x)) > 3:
            continue
        miss = next((t for t in outer if not x & t), None)
        if miss is None:
            supports.append(x)
        else:
            rejected.append([mask(x), mask(miss)])
    pairs = []
    for x, y in combinations_with_replacement(supports, 2):
        if len(edges(x) | edges(y)) <= 3:
            t = next(t for t in inner if not t & (x | y))
            pairs.append([mask(x), mask(y), mask(t)])
    losses = []
    for b in subsets(3):
        left = {i for i in s if not any(i in t and not b & t for t in single)}
        losses.append([mask(b), mask(left)])
    return dict(tops=list(map(mask, tops)), accepted=list(map(mask, supports)),
                rejected=rejected, pairs=pairs, losses=losses)


if __name__ == '__main__':
    data = make()
    print('{')
    for n, (key, rows) in enumerate(data.items()):
        if n:
            print(',')
        print(f'  "{key}": [')
        print(',\n'.join('    ' + json.dumps(row) for row in rows))
        print('  ]', end='')
    print('\n}')
