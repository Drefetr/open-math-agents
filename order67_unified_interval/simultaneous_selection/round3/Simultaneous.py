"""Sum singleton comparisons after choosing the exterior. See Simultaneous.md."""
from functools import cache
from itertools import combinations_with_replacement

from Layer import pay


@cache
def effective(a, f, b, h, r, j, t, e):
    """t exterior spokes are kept in both graphs of this particular pair."""
    bb, hh = b + t, h if f else j
    assert bb + hh <= b + h
    full, outside = pay(a, f, bb, hh, r, j, e)
    if not hh and h and r and bb >= 10:
        n = a - r
        z = (17, 8, 3, 0)[bb - 10]
        beta = min(195 - 14 * bb, n + z, (14 - bb) * bb + 2 * z)
        undo = 4 * max(0, 2 * n - beta)
        full += undo
        outside += undo
    return full, outside


def profiles(tri, f, b, q, s):
    """Yield sorted t triples and signed omission counts."""
    if f or q == 0:
        yield (0, 0, 0), 0
    elif b >= 6 and q == s:
        if tri:
            assert q <= 2
            yield (0, 0, q - 1), -1
        else:
            yield (0, 0, 0), -q
    else:
        for t in combinations_with_replacement(range(q + 1), 3):
            if b >= 6:
                if sum(t) == q:
                    yield t, 0
            elif tri:
                assert s == 2
                if t[0] >= 1 and t[2] >= 2 and sum(t) <= q + 2:
                    yield t, q + 2 - sum(t)
            elif t[0] >= s and sum(t) <= q + 2 * s:
                yield t, q + 2 * s - sum(t)


@cache
def costs(tri, a, e, f, b, h, r, j, s):
    choices = list(profiles(tri, f, b, h - j, s))
    out = {}
    for i, prices in enumerate(((0, 3500), (0,))):
        for p in prices:
            out['t', i, p] = max(
                sum(effective(a, f, b, h, r, j, u, e)[i] for u in ts) + p * w
                for ts, w in choices)
    return out


def augment(M, tri, e=20, cap=4):
    # Apply only to Three.strengthen at these excess and crossing bounds.
    assert e == 20 and cap == 4
    for v, z, c in M.cols:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            c.update(costs(tri, 31, e, f, b, d - b, r, j, s))
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=str)
    return M
