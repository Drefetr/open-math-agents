"""Fixed-size selection under the imported X floors. Run with python3 -B."""
import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'five'))
from Six import force, bonus, remove, RAMSEY


def populations(H, X):
    """Histogram of bonuses 0..3 with sum(counts)+bonus = X and at most H vertices."""
    for n in range((X + 3) // 4, H + 1):
        for f in range(n + 1):
            for c in range(n - f + 1):
                b = X - n - 3 * f - 2 * c
                if 0 <= b <= n - f - c:
                    yield (n - f - b - c, b, c, f)


def rows(p, i, t):
    """Necessary neighbour counts if every independent six has bonus below t."""
    q = tuple(x - int(j == i) for j, x in enumerate(p))
    for h in product(*(range(min(13, x) + 1) for x in q)):
        if sum(h) > 13:
            continue
        if sum(h) >= 6 and bonus(h) - bonus(remove(h, 6)) >= t:
            continue
        g = tuple(x - y for x, y in zip(q, h))
        if not force(g, 5, t - i):
            yield h


def check(H, X, weight):
    t = weight - 60
    hist = list(populations(H, X))
    left = [p for p in hist if not force(p, 6, t)]
    for p in left:
        # Two nonadjacent twelves extend via four common nonneighbours of weight >=11.
        if t <= 8 and p[2] >= 3 and sum(p[1:]) >= 2 + 26 + RAMSEY[4]:
            continue
        assert p == (12, 13, 1, 11)
        # All 11 thirteens must see the sole twelve, which can see only five of them.
        assert list(rows(p, 3, t)) == [(0, 12, 1, 0)]
        assert list(rows(p, 2, t)) == [(0, 0, 0, 5)]
    print(H, X, weight, len(hist), len(left))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print('H X weight populations after_recurrence')
    for key in [(42, 79, 66), (42, 85, 67), (42, 87, 68), (40, 80, 66), (37, 85, 68)]:
        check(*key)
