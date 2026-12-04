"""Check the remaining rooted T cuts at a sole bare high isolate."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from Order67TerminalScreen import vertices


SIZE = 13
ROOT = 6
WIDTH = 6
SELECTED = (1 << WIDTH) - 1
FULL = (1 << SIZE) - 1


@cache
def masks_of_size(n, width=WIDTH):
    return tuple(sum(1 << v for v in chosen) for chosen in combinations(range(width), n))


PAIRS = tuple((a, b) for a, b in combinations(masks_of_size(2), 2) if not a & b)


def columns(k, residual):
    groups = (PAIRS,) * (6 - k) + (tuple((x,) for x in masks_of_size(3)),) * (k - 3) + (
        tuple((x,) for x in masks_of_size(2)),
    ) * (k - 3)
    chosen = []

    def visit(position, remainder, first):
        if position == len(groups):
            if not any(remainder):
                yield tuple(chosen)
            return
        available = sum(1 << v for v, count in enumerate(remainder) if count > 0)
        forced = sum(1 << v for v, count in enumerate(remainder) if count == len(groups) - position)
        group = groups[position]
        for index in range(first, len(group)):
            masks = group[index]
            joined = sum(masks)
            if joined & ~available or forced & ~joined:
                continue
            next_remainder = tuple(value - bool(joined & (1 << i)) for i, value in enumerate(remainder))
            lower = index if position + 1 < len(groups) and group == groups[position + 1] else 0
            chosen.append(masks)
            yield from visit(position + 1, next_remainder, lower)
            chosen.pop()

    yield from visit(0, residual, 0)


def permutation_tables(k, root_mask):
    groups = {}
    for v in range(WIDTH):
        kind = (v < k, bool(root_mask & (1 << v)))
        groups.setdefault(kind, []).append(v)
    for choices in product(*(permutations(group) for group in groups.values())):
        table = list(range(WIDTH))
        for group, permutation in zip(groups.values(), choices, strict=True):
            for v, new in zip(group, permutation, strict=True):
                table[v] = new
        yield tuple(sum(1 << table[v] for v in vertices(bits)) for bits in range(1 << WIDTH))


def identity_key(k, groups):
    return (tuple(sorted(tuple(sorted(pair)) for pair in groups[:6 - k])),
            tuple(sorted(groups[6 - k:3])), tuple(sorted(groups[3:])))


def graph_for(k, root_mask, groups):
    graph = [0] * SIZE
    graph[ROOT] = root_mask
    for v in vertices(root_mask):
        graph[v] = 1 << ROOT
    first = ROOT + 1
    for columns in groups:
        for offset, mask in enumerate(columns):
            v = first + offset
            graph[v] = mask | ((1 << (first + (1 - offset))) if len(columns) == 2 else 0)
            for u in vertices(mask):
                graph[u] |= 1 << v
        first += len(columns)
    tens = ((1 << k) - 1) | (1 << ROOT) | (((1 << (9 - k)) - 1) << (ROOT + 1))
    return tuple(graph), tens


def has_local_rows(graph, tens, minimum):
    for x in vertices(tens):
        old = graph[x]
        available = FULL & ~((1 << x) | old)
        for y in vertices(old):
            available &= ~graph[y]
        for extra in combinations(vertices(available), 3):
            added = sum(1 << v for v in extra)
            if any(graph[v] & added for v in extra):
                continue
            chosen = old | added
            if (x == ROOT and chosen != SELECTED) or (chosen & tens).bit_count() < minimum:
                continue
            if any((graph[v] & chosen).bit_count() < 2
                   for v in vertices(FULL & ~(chosen | (1 << x)))):
                continue
            break
        else:
            return False
    return True


TEN_T_COUNTS = {
    (3, 56): (27, 3), (3, 25): (72, 22), (3, 11): (162, 45), (3, 7): (405, 19),
    (4, 49): (753, 79), (4, 19): (1548, 417), (4, 7): (3210, 305),
    (5, 35): (3231, 313), (5, 7): (5904, 570),
}


def replay_ten():
    for k in (3, 4, 5):
        for old_t in range(k - 3, 4):
            root_mask = (1 << old_t) - 1 | (((1 << (3 - old_t)) - 1) << k)
            residual = tuple(3 - (v >= k) - bool(root_mask & (1 << v)) for v in range(WIDTH))
            tables = tuple(permutation_tables(k, root_mask))
            seen, counts = set(), Counter()
            for group in columns(k, residual):
                counts['labeled cuts'] += 1
                key = min(identity_key(k, tuple(tuple(table[n] for n in column) for column in group))
                          for table in tables)
                if key in seen:
                    continue
                seen.add(key)
                counts['cuts'] += 1
                graph, tens = graph_for(k, root_mask, group)
                if has_local_rows(graph, tens, k):
                    raise ValueError(f'Ten-T cut admits local rows: {graph}, {tens}')
            if (counts['labeled cuts'], counts['cuts']) != TEN_T_COUNTS[k, root_mask]:
                raise ValueError(f'Unexpected ten-T cut census: {k}, {root_mask}, {counts}')
            print(json.dumps(dict(tens=10, chosen=k, root_mask=root_mask, counts=counts)), flush=True)


def cubic_roots():
    """Rooted cubic graphs with the six omitted Ts inducing a matching."""
    subsets = masks_of_size(2, width=5)
    pairs = tuple((a, b) for a, b in combinations(subsets, 2) if not a & b)
    for matched in combinations_with_replacement(pairs, 3):
        columns = sum(matched, ())
        row_counts = tuple(sum(bool(mask & (1 << i)) for mask in columns) for i in range(5))
        if row_counts != (2, 2, 2, 3, 3):
            continue
        graph = [0] * 12
        for i in range(3):
            graph[i] |= 1 << 5
            graph[5] |= 1 << i
        for k, column in enumerate(columns):
            v = 6 + k
            graph[v] = column | (1 << (6 + (k ^ 1)))
            for u in vertices(column):
                graph[u] |= 1 << v
        yield tuple(graph)


def cubic_has_local_rows(graph):
    full = (1 << len(graph)) - 1
    for x, old in enumerate(graph):
        available = full & ~((1 << x) | old)
        for u in vertices(old):
            available &= ~graph[u]
        for u, v in combinations(vertices(available), 2):
            if graph[u] & (1 << v):
                continue
            chosen = old | (1 << u) | (1 << v)
            if x == 5 and chosen != 31:
                continue
            omitted = full & ~(chosen | (1 << x))
            if all((graph[w] & omitted).bit_count() == 1 for w in vertices(omitted)):
                break
        else:
            return False
    return True


def replay_twelve():
    count = 0
    for graph in cubic_roots():
        count += 1
        if cubic_has_local_rows(graph):
            raise ValueError(f'Twelve-T cubic cut admits local rows: {graph}')
    if count != 27:
        raise ValueError(f'Unexpected cubic root census: {count}')
    print(json.dumps(dict(tens=12, cuts=count)), flush=True)


if __name__ == '__main__':
    replay_ten()
    replay_twelve()
