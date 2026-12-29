"""Labelled inputs for the replay. No search or solver."""
import json
import sys
from itertools import combinations


def instance(n, r, h, edge, relabel=lambda x: x):
    return dict(n=n, r=r, h=h, zero=relabel(0),
                edges=[[relabel(i), relabel(j)] for i, j in combinations(range(n), 2)
                       if edge(i, j)])


def example(name):
    if name in ('35', 'cheap', 'permuted'):
        return instance(35, 8, 7 if name != 'cheap' else 4,
                        lambda i, j: min(j-i, 35-j+i) in (8, 12, 14, 17),
                        (lambda x: (12*x + 3) % 35) if name == 'permuted' else (lambda x: x))
    if name == '13':
        return instance(13, 4, 3, lambda i, j: min(j-i, 13-j+i) in (1, 5))
    if name.startswith('andrasfai'):
        return instance(26, 9, int(name.removeprefix('andrasfai')),
                        lambda i, j: 9 <= j-i <= 17)
    if name == 'bipartite':
        return instance(6, 3, 1, lambda i, j: i < 3 <= j)
    raise ValueError(name)


if __name__ == '__main__':
    print(json.dumps(example(sys.argv[1])))
