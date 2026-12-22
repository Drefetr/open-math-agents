"""Integer-only replay for all family certificates. Python 3.9 or later."""
import json
from pathlib import Path
from functools import lru_cache
from Families import profiles, eligible, column, rhs, baseline, objectives

UNIT = 10**7


@lru_cache(None)
def prices():
    return json.loads(Path(__file__).with_name('Prices.json').read_text())


def dot(row, y):
    return sum(row[i]*v for i, v in y)


def state(H, N, E, internal, a=None):
    """After replay, return upper bounds for X, n12, n11+n12+n13 and n11.
    None means infeasible. E and internal may be a lower and an upper bound.
    """
    assert E >= baseline(H)[0] and internal <= baseline(H)[1]
    cost = rhs(H, N, E, internal, a)
    ys = prices()[H-33][N]
    values = tuple(dot(cost, y)//UNIT for y in ys)
    if min(values) < 0:
        return None
    assert 4 <= len(values) <= 8
    X, d, w, n11 = values[:4]
    X = min((X, *values[4:]))
    if X < 4*N or w < N:
        return None
    return min(X, 2*H+2*N+d, H+2*N+w+d), min(d, w-N), w, min(n11, w-N)


# Upper limits for twice the ambient edge count on A less 8a.
# inactive_recurrence/Boundary24.md and coverage.csv, with u,m >= 0.
AMBIENT = (24,30,34,40,46,50,56,62,68,72,78)


def by_count(H, a, E, r=None):
    """Bounds by N at support order a and R-excess E.
    The optional r is the number of inactive lows, fixed by H and a.
    Internal incidence bound uses all low vertices.
    """
    assert 33 <= H <= 43 and 24 <= a <= 67-H and E >= 0
    if r is None:
        r = 67-H-a
    assert r == 67-H-a
    E = max(E, baseline(H)[0], 2*(a//4+1), 20 if a == 24 else 0)
    cap = AMBIENT[a-24]
    if E > cap:
        return {}
    internal = min(5*(67-H)-E, cap-E+10*r)
    return {n: v for n in range(H+1)
            if (v := state(H, n, E, internal, a)) is not None}


def conditional(H, a, E, r=None):
    """Upper bound on X or None for a contradictory state."""
    return max((v[0] for v in by_count(H,a,E,r).values()), default=None)


def verify(H):
    labels = list(profiles())
    assert len(labels) == 2086
    assert len(prices()[H-33]) == H+1
    cost = rhs(H, 0, *baseline(H))
    count = 0
    for N, ys in enumerate(prices()[H-33]):
        assert len(ys) == 1 or 4 <= len(ys) <= 8
        for y in ys:
            assert all(type(i) is int and 0 <= i < len(cost) and type(v) is int
                       and (i < 9 or v < 0) for i, v in y)
        if len(ys) == 1:
            assert dot(rhs(H, N, *baseline(H)), ys[0]) < 0
        for profile in labels:
            if not eligible(profile, N):
                continue
            row = column(H, N, profile)
            assert len(row) == len(cost)
            targets = (0,) if len(ys) == 1 else (
                objectives(profile) + (max(0, profile[0]-9),)*(len(ys)-4))
            for target, y in zip(targets, ys):
                assert dot(row, y) >= UNIT*target, (H, N, profile, target)
                count += 1
    return count


def table(H):
    bounds = {n: state(H, n, *baseline(H)) for n in range(H+1)}
    possible = {n: v for n, v in bounds.items() if v is not None}
    vals = [max(col) for col in zip(*possible.values())]
    joint = max(n + v[1] for n, v in possible.items())
    trade = max(2*n + v[1] for n, v in possible.items())
    end = possible[max(possible)]
    return [H, max(possible), joint, *vals, trade, end[1], end[0]]


def projection(H):
    """Projection used for the main table and its conditional examples."""
    h, N, joint, X, d, w, n11, trade, last_d, last_x = table(H)
    return (N, X, trade, last_d, last_x, conditional(h,24,20))


EXPECTED = (
    (15, 98,36,1, 89, 94), (16,102,38,1, 93, 98), (17,106,40,1, 97,103),
    (17,112,42,4,102,108), (18,116,44,3,104,112), (19,121,46,2,106,117),
    (20,127,49,0,103,123), (21,132,52,2,111,128), (22,137,55,2,117,133),
    (23,141,57,4,121,137), (21,141,55,2,112,141),
)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert len(prices()) == 11
    print('H  n13  X  n12+2n13  n12_at_cap  X_at_cap  X_at_order24')
    total = 0
    for H in range(33, 44):
        total += verify(H)
        row = projection(H)
        assert row == EXPECTED[H-33]
        print(H, *row, flush=True)
    assert conditional(33,34,44,0) == 80
    assert state(39,20,*baseline(39)) == (103,0,31,11)
    assert table(33)[2] == 32
    assert tuple(max(by_count(h,24,20)) for h in range(33,44)) == (
        14,15,15,16,17,17,19,19,20,21,21)
    print('Verified', total, 'pointwise inequalities.')
