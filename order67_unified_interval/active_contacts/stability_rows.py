"""Extra integer rows for the reduced host. See Stability.md."""
from functools import lru_cache
from contacts import system
from deletion_rows import delete_count
from exterior import complement
from weighted_cost import weighted


def cut(L):
    """L = number of inactive lows, all of positive marked degree."""
    assert 0 <= L <= 10
    if L < 2:
        return 5*L
    if 3 <= L <= 6:
        return 10
    return 9 if L <= 8 else 8


def cases(L):
    # Number of positive exterior vertices is L plus the mixed highs.
    if L == 0:
        return [(0, 0), (5, 1), (9, 2), (10, None)]
    if L == 1:
        return [(5, 0), (9, 1), (10, None)]
    if L == 2:
        return [(9, 0), (10, None)]
    return [(cut(L), None)]


def extra(d, b, k, p, q, target):
    h = d-b
    H = b >= 6
    penalty = {0:0, 5:160, 6:128, 7:32}.get(h, 0)
    rate = {0:0, 5:32, 6:35, 7:40}.get(h, 0)
    cost = {0:0, 5:-40, 6:-32, 7:-8, 8:24, 9:68, 10:96, 11:110, 12:120, 13:130}
    return {
        'adaptive': 10*(h-q) if k else cost[h]-{5:2, 6:1}.get(h, 0)*q,
        'mixed32': (rate*q-penalty if H else 0 if k else 40*(h-q)),
        'small32': (0 if k else rate*q-penalty if h<=7 else 40*(h-q)),
        'few': -int(H and h > 0),
    }


@lru_cache(None)
def compare(a, j, d, b, k, p, q):
    args = a, j, d, b, k, p, q, 0
    return weighted(*args), complement(*args)


def extended(a, states):
    eq, rhs, columns = system(a, states)
    sizes = sorted({delete_count(a, e) for e, D, L in states})
    for tag, row, obj in columns:
        if tag[0] != 'v':
            continue
        row.update(extra(*tag[1:]))
        for j in sizes:
            row['all'+str(j)], row['out'+str(j)] = compare(a, j, *tag[1:-1])
    return eq, rhs, columns
