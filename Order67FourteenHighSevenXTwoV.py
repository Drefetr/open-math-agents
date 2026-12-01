"""Independent standard-library replay of seven X exact-twelve high supports."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import json


X = tuple(range(7))
V = (7, 8)
OTHER = tuple(range(9, 14))
H = tuple(range(14))
ALL = (1 << 14) - 1
X_MASK = (1 << 7) - 1
V_MASK = (1 << 7) | (1 << 8)
TYPE_DEGREE = dict(A=3, D=4, C=5, P=6)
DEGREE_TYPE = {h: k for k, h in TYPE_DEGREE.items()}
PROFILES = {
    '5A': (5, 0, 'A', 3, 0), '5D': (5, 0, 'D', 2, 0), '5C': (5, 0, 'C', 2, 1),
    '4A': (4, 0, 'AA', 2, 0), '4C': (4, 1, 'C', 2, 0), '4P': (4, 1, 'P', 1, 0),
    '3A': (3, 1, 'AC', 1, 0),
}
PROFILE_VALUE = {(x, z, ''.join(sorted(types))): (sigma, excess)
                 for x, z, types, sigma, excess in PROFILES.values()}
EXPECTED = {
    '5A': (3, 87920, 975, 25440), '5D': (1, 22920, 269, 2764),
    '5C': (1, 50570, 557, 3238), '4A': (1, 61935, 1571, 5384),
    '4C': (3, 39077, 1943, 27897), '4P': (1, 5067, 273, 1362),
    '3A': (1, 19572, 3575, 9691),
}


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_of(indices):
    return sum(1 << v for v in indices)


def make_row_maps(row_types):
    by_type = tuple(tuple(i for i, kind in enumerate(row_types) if kind == k)
                    for k in sorted(set(row_types)))
    result = []
    for new_positions in product(*(permutations(group) for group in by_type)):
        permutation = list(range(6))
        for group, image in zip(by_type, new_positions):
            for i, j in zip(group, image):
                permutation[i] = j
        if permutation != list(range(6)):
            result.append(tuple(mask_of(permutation[j] for j in vertices(m)) for m in range(64)))
    return tuple(result)


def root_cuts(profile, stats):
    x, z, types, sigma, excess = PROFILES[profile]
    chosen = (*X[1:1+x], *V[:z], *OTHER[:len(types)])
    support = mask_of(chosen)
    needs = (2,) * x + (1,) * z + tuple(TYPE_DEGREE[k] for k in types)
    column_groups = ((0,), X[x+1:], V[z:], OTHER[len(types):])
    columns = sum(column_groups, ())
    row_maps = make_row_maps('X'*x+'V'*z+types)
    options = tuple(tuple(mask_of(c) for c in combinations(range(6), count)) for count in range(4))

    for outside_x, outside_v, outside_other in product(
            combinations_with_replacement(range(3), len(column_groups[1])),
            combinations_with_replacement(range(2), len(column_groups[2])),
            combinations_with_replacement(range(4), len(column_groups[3]))):
        crossing = (2, *outside_x, *outside_v, *outside_other)
        if sum(max(0, 2-d) for d in crossing) != sigma or sum(max(0, d-2) for d in crossing) != excess:
            continue
        blocks = []
        pos = 0
        for indices in column_groups:
            for i in range(len(indices)):
                index = pos+i
                if i == 0 or crossing[index] != crossing[index-1]:
                    blocks.append([])
                blocks[-1].append(index)
            pos += len(indices)
        earlier = {b: a for block in blocks for a, b in zip(block, block[1:])}
        stats['row_patterns'] += 1

        def search(at, remaining, masks):
            if at == len(columns):
                assert not any(remaining)
                stats['column_normalized'] += 1
                for transform in row_maps:
                    alternate = tuple(x for block in blocks for x in sorted(transform[masks[j]] for j in block))
                    if alternate < masks:
                        return
                stats['cuts'] += 1
                adj = [0] * 14
                for v, row in zip(columns, masks):
                    for j in vertices(row):
                        w = chosen[j]
                        adj[v] |= 1 << w
                        adj[w] |= 1 << v
                yield adj, support, columns
                return
            minimum = masks[earlier[at]] if at in earlier else 0
            possible = mask_of(i for i, n in enumerate(remaining) if n)
            for mask in options[crossing[at]]:
                if mask < minimum or mask & ~possible:
                    continue
                left = tuple(n - bool(mask & (1 << i)) for i, n in enumerate(remaining))
                if max(left) <= len(columns) - at - 1:
                    yield from search(at+1, left, masks + (mask,))

        assert sum(needs) == sum(crossing)
        yield from search(0, needs, ())


def completions(adj, outside):
    remaining = [max(0, 2-adj[v].bit_count()) if v in X else max(0, 1-adj[v].bit_count()) if v in V
                 else -1 for v in H]
    edges = tuple((u, v) for u, v in combinations(outside, 2) if remaining[u] and remaining[v])

    def add(at):
        if at == len(edges):
            if all(remaining[v] == 0 for v in (*X, *V)):
                yield adj
            return
        u, v = edges[at]
        neighbors_left = edges[at+1:]
        # The exclusion branch is impossible if this is the last edge of a
        # still-unsaturated fixed-degree vertex.
        if all(remaining[w] <= 0 or any(w in pair for pair in neighbors_left) for w in (u, v)):
            yield from add(at+1)
        if remaining[u] and remaining[v] and not (adj[u] & adj[v]):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            for w in (u, v):
                if remaining[w] > 0:
                    remaining[w] -= 1
            yield from add(at+1)
            for w in (u, v):
                if remaining[w] >= 0:
                    remaining[w] += 1
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

    yield from add(0)


def terminal_options(adj, degrees, mark):
    old = adj[mark]
    blocked = old | (1 << mark)
    for v in vertices(old):
        blocked |= adj[v]
    extras = tuple(vertices(ALL ^ blocked))
    for four in combinations(extras, 4):
        extra = mask_of(four)
        if any(adj[v] & extra for v in four):
            continue
        chosen = old | extra
        x, z = (chosen & X_MASK).bit_count(), (chosen & V_MASK).bit_count()
        types = tuple(DEGREE_TYPE.get(degrees[v], '?') for v in vertices(chosen & ~(X_MASK | V_MASK)))
        profile = PROFILE_VALUE.get((x, z, ''.join(sorted(types))))
        if profile is None:
            continue
        crossed = tuple((adj[v] & chosen).bit_count() for v in vertices(ALL ^ chosen ^ (1 << mark)))
        if (sum(max(0, 2-d) for d in crossed), sum(max(0, d-2) for d in crossed)) == profile:
            yield chosen


def run(profile):
    stats = Counter()
    for partial, root, outside in root_cuts(profile, stats):
        for adj in completions(partial, outside):
            stats['graphs'] += 1
            degrees = [row.bit_count() for row in adj]
            good = X_MASK | V_MASK | mask_of(v for v in OTHER if degrees[v] in (3, 5))
            for mark in X[1:]:
                if not any(not (root & (1 << mark) or support & 1)
                           or (support & root & good).bit_count() <= 2
                           for support in terminal_options(adj, degrees, mark)):
                    stats['terminal'] += 1
                    break
            else:
                raise ValueError(f'Compatible high graph at {profile}: {adj}')
    actual = tuple(stats[k] for k in ('row_patterns', 'column_normalized', 'cuts', 'graphs'))
    if actual != EXPECTED[profile] or stats['terminal'] != stats['graphs']:
        raise ValueError(f'Unexpected counts at {profile}: {dict(stats)}')
    print(json.dumps(dict(profile=profile, **stats, survivors=0)), flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=PROFILES)
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else PROFILES:
        run(profile)
