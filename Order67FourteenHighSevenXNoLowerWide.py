"""Three optimistic wide-terminal exclusions with seven X and no other eights or Y."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

from Order67FourteenHighSevenXTwoV import make_row_maps, mask_of, vertices
from Order67TerminalScreen import ALL


X = tuple(range(7))
GENERIC = tuple(range(7, 14))
X_MASK = (1 << 7) - 1
ROOT = mask_of((1, 2, 3, 4, 5, 7))
CHOSEN = tuple(vertices(ROOT))
OMITTED = ((0,), (6,), GENERIC[1:])
COLUMNS = sum(OMITTED, ())
ROOT_TYPES = {'C': (11, 6), 'Q': (10, 5), 'F': (10, 4)}
EXPECTED = {'C': (6, 1163, 413626), 'Q': (2, 160, 50600), 'F': (1, 29, 1755)}
ROW_MAPS = make_row_maps('XXXXXG')
HITS = tuple(tuple(mask_of(row) for row in combinations(range(6), d)) for d in range(4))


def cuts(grade, lows, stats):
    needs = (2,) * 5 + (grade - lows,)
    shortage_limit = lows - 4
    excess_limit = grade - 10
    for outside_x, outside_generic in product(range(3), combinations_with_replacement(
            range(3 + excess_limit), len(OMITTED[-1]))):
        crossing = (2, outside_x, *outside_generic)
        shortage = sum(max(0, 2 - d) for d in crossing)
        excess = sum(max(0, d - 2) for d in crossing)
        if sum(crossing) != sum(needs) or shortage > shortage_limit or excess > excess_limit:
            continue
        blocks = []
        start = 0
        for group in OMITTED:
            for offset in range(len(group)):
                i = start + offset
                if offset == 0 or crossing[i] != crossing[i - 1]:
                    blocks.append([])
                blocks[-1].append(i)
            start += len(group)
        previous = {b: a for block in blocks for a, b in zip(block, block[1:])}
        stats['row_patterns'] += 1

        def fill(at, remaining, rows):
            if at == len(COLUMNS):
                assert not any(remaining)
                for transform in ROW_MAPS:
                    alternate = tuple(row for block in blocks
                                      for row in sorted(transform[rows[i]] for i in block))
                    if alternate < rows:
                        return
                adjacency = [0] * 14
                for v, row in zip(COLUMNS, rows):
                    for i in vertices(row):
                        w = CHOSEN[i]
                        adjacency[v] |= 1 << w
                        adjacency[w] |= 1 << v
                stats['cuts'] += 1
                yield adjacency, min(shortage_limit - shortage, excess_limit - excess)
                return
            minimum = rows[previous[at]] if at in previous else 0
            available = mask_of(i for i, d in enumerate(remaining) if d)
            for row in HITS[crossing[at]]:
                if row < minimum or row & ~available:
                    continue
                next_remaining = tuple(d - bool(row & (1 << i)) for i, d in enumerate(remaining))
                if max(next_remaining) <= len(COLUMNS) - at - 1:
                    yield from fill(at + 1, next_remaining, rows + (row,))

        yield from fill(0, needs, ())


def completions(adjacency):
    remaining = [2 - adjacency[v].bit_count() if v in X else -1 for v in range(14)]
    edges = tuple((u, v) for u, v in combinations(COLUMNS, 2)
                  if remaining[u] and remaining[v] and not adjacency[u] & adjacency[v])
    degree_left = [0] * 14
    for u, v in edges:
        degree_left[u] += 1
        degree_left[v] += 1

    def fill(at):
        if at == len(edges):
            if not any(remaining[v] for v in X):
                yield adjacency
            return
        u, v = edges[at]
        degree_left[u] -= 1
        degree_left[v] -= 1
        if remaining[u] <= degree_left[u] and remaining[v] <= degree_left[v]:
            yield from fill(at + 1)
        if remaining[u] and remaining[v] and not adjacency[u] & adjacency[v]:
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
            for w in (u, v):
                if remaining[w] > 0:
                    remaining[w] -= 1
            yield from fill(at + 1)
            for w in (u, v):
                if w in X:
                    remaining[w] += 1
            adjacency[u] ^= 1 << v
            adjacency[v] ^= 1 << u
        degree_left[u] += 1
        degree_left[v] += 1

    yield from fill(0)


def optimistic_lows(adjacency, root_lows):
    lows = [8] * len(X) + [root_lows]
    for v in GENERIC[1:]:
        degree = adjacency[v].bit_count()
        types = [c for c in range(8) if 6 <= degree + c <= 11 and degree + 2 * c <= 17
                 and (degree + c < 11 or c == 6 or c == 5 and not adjacency[v] & X_MASK)]
        if not types:
            return None
        lows.append(max(types))
    return tuple(lows)


def x_terminal(adjacency, lows, degrees, mark, root_slack, pure):
    old = adjacency[mark]
    blocked = old | (1 << mark)
    for v in vertices(old):
        blocked |= adjacency[v]
    for four in combinations(vertices(ALL ^ blocked), 4):
        extra = mask_of(four)
        support = old | extra
        if any(adjacency[v] & extra for v in four) or (support & X_MASK).bit_count() == 6:
            continue
        shared = (ROOT & support & pure).bit_count()
        if ROOT & (1 << mark) and shared > 2 + root_slack:
            continue
        raw = sum(degrees[v] - 10 for v in vertices(support))
        deficit = sum(8 - lows[v] for v in vertices(support))
        if raw < 0 or deficit > 4:
            continue
        crossing = tuple((adjacency[v] & support).bit_count()
                         for v in vertices(ALL ^ support ^ (1 << mark)))
        spare_raw = raw - sum(max(0, d - 2) for d in crossing)
        spare_cap = 4 - deficit - sum(max(0, 2 - d) for d in crossing)
        slack = min(spare_raw, spare_cap)
        if slack >= 0 and (not support & 1 or shared <= 2 + slack):
            return True
    return False


def run():
    for kind, (root_grade, root_lows) in ROOT_TYPES.items():
        stats = Counter()
        pure = X_MASK | ((1 << 7) if kind == 'C' else 0)
        for partial, root_slack in cuts(root_grade, root_lows, stats):
            for adjacency in completions(partial):
                stats['graphs'] += 1
                lows = optimistic_lows(adjacency, root_lows)
                if lows is None:
                    continue
                degrees = tuple(adjacency[v].bit_count() + lows[v] for v in range(14))
                if all(x_terminal(adjacency, lows, degrees, mark, root_slack, pure) for mark in X[1:]):
                    raise ValueError(('Unexpected optimistic completion', kind, adjacency, lows))
        if tuple(stats[k] for k in ('row_patterns', 'cuts', 'graphs')) != EXPECTED[kind]:
            raise ValueError(('Unexpected census', kind, dict(stats)))
        print(json.dumps(dict(root=kind, **stats, optimistic=0), sort_keys=True))


if __name__ == '__main__':
    run()
