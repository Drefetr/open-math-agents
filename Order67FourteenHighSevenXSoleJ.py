"""Replay the sole bare-isolated eight-spoke high with seven exact twelves."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json


X = tuple(range(7))
OTHER = tuple(range(7, 13))
H = tuple(range(13))
ALL = (1 << 13) - 1
X_MASK = (1 << 7) - 1
TYPE_DEGREE = dict(A=3, D=4, C=5)
DEGREE_TYPE = {h: k for k, h in TYPE_DEGREE.items()}
# J is isolated and omitted in these four profiles. Charge its two units
# of shortage before representing the other thirteen highs.
PROFILES = {
    '5A': (5, 'A', 1, 0), '5D': (5, 'D', 0, 0),
    '5C': (5, 'C', 0, 1), '4A': (4, 'AA', 0, 0),
}
PROFILE_VALUE = {(x, ''.join(sorted(types))): (sigma, excess)
                 for x, types, sigma, excess in PROFILES.values()}
# Crossing patterns, column-normalized cuts, cuts, completions, missing
# terminals, incompatible supports, witness exclusions and support choices.
EXPECTED = {
    '5A': (2, 15850, 196, 24269, 24268, 0, 1, 2),
    '5D': (1, 4000, 54, 2318, 2318, 0, 0, 0),
    '5C': (1, 9930, 122, 1873, 1873, 0, 0, 0),
    '4A': (1, 13591, 387, 4506, 4496, 4, 6, 15),
}
COUNTS = ('row_patterns', 'column_normalized', 'cuts', 'graphs',
          'terminal', 'overlap', 'witness_cut', 'high_assignments')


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
    x, types, sigma, excess = PROFILES[profile]
    chosen = (*X[1:1+x], *OTHER[:len(types)])
    support = mask_of(chosen)
    needs = (2,) * x + tuple(TYPE_DEGREE[k] for k in types)
    column_groups = ((0,), X[x+1:], OTHER[len(types):])
    columns = sum(column_groups, ())
    row_maps = make_row_maps('X'*x+types)
    options = tuple(tuple(mask_of(c) for c in combinations(range(6), count)) for count in range(4))

    for outside_x, outside_other in product(
            combinations_with_replacement(range(3), len(column_groups[1])),
            combinations_with_replacement(range(4), len(column_groups[2]))):
        crossing = (2, *outside_x, *outside_other)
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
                adj = [0] * 13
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
    remaining = [2-adj[v].bit_count() if v in X else -1 for v in H]
    edges = tuple((u, v) for u, v in combinations(outside, 2) if remaining[u] and remaining[v])

    def add(at):
        if at == len(edges):
            if all(remaining[v] == 0 for v in X):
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


def terminal_options(adj, degrees, mark, maximum_x):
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
        x = (chosen & X_MASK).bit_count()
        if x > maximum_x:
            continue
        types = tuple(DEGREE_TYPE.get(degrees[v], '?') for v in vertices(chosen & ~X_MASK))
        profile = PROFILE_VALUE.get((x, ''.join(sorted(types))))
        if profile is None:
            continue
        crossed = tuple((adj[v] & chosen).bit_count() for v in vertices(ALL ^ chosen ^ (1 << mark)))
        if (sum(max(0, 2-d) for d in crossed), sum(max(0, d-2) for d in crossed)) == profile:
            yield chosen


def compatible_supports(domains, good):
    def search(current):
        current = list(current)
        changed = True
        while changed:
            changed = False
            for i, j in permutations(X, 2):
                old = current[i]
                new = tuple(s for s in old if any(
                    not ((s & (1 << j)) or (t & (1 << i))) or (s & t & good).bit_count() <= 2
                    for t in current[j]))
                if not new:
                    return
                if len(new) < len(old):
                    current[i] = new
                    changed = True
        branching = [i for i in X if len(current[i]) > 1]
        if not branching:
            yield tuple(choices[0] for choices in current)
            return
        mark = min(branching, key=lambda v: len(current[v]))
        for choice in current[mark]:
            narrowed = tuple((choice,) if i == mark else current[i] for i in X)
            yield from search(narrowed)

    yield from search(tuple(domains))


def discarded_pairing(adj, supports, good):
    @lru_cache(maxsize=None)
    def permitted(low):
        return (low.bit_count() <= 5
                and all((low & support).bit_count() <= 2 for support in supports)
                and all(not (adj[v] & low) for v in vertices(low)))

    @lru_cache(maxsize=None)
    def forced_drop(marks, low):
        missing = low & X_MASK & ~marks
        return mask_of(mark for mark in vertices(missing)
                       if (low & ~(1 << mark)) & ~can_meet_retained[mark])

    can_meet_retained = tuple(
        mask_of(v for v in vertices(ALL ^ support ^ (1 << mark)) if (adj[v] & support).bit_count() < 2)
        for mark, support in enumerate(supports)
    )
    choices = []
    for mark, support in enumerate(supports):
        entrants = support & ~adj[mark]
        first, *others = vertices(entrants)
        assert len(others) == 3 and not (adj[mark] & ~support)
        alternatives = []
        for partner in others:
            first_pair = (1 << first) | (1 << partner)
            second_pair = entrants ^ first_pair
            old = 1 << mark
            first_low = old | (first_pair & good)
            second_low = old | (second_pair & good)
            if permitted(first_low) and permitted(second_low):
                alternatives.append(((old, first_low), (old, second_low)))
        if not alternatives:
            return False
        choices.append(alternatives)

    @lru_cache(maxsize=None)
    def join(parts):
        for at, (marks, low) in enumerate(parts):
            need = forced_drop(marks, low)
            if need:
                one = need & -need
                break
        else:
            return True
        for other, (more, neighbors) in enumerate(parts):
            merged = low | neighbors
            if more & one and not (marks & more) and permitted(merged):
                keep = [part for i, part in enumerate(parts) if i not in (at, other)]
                keep.append((marks | more, merged))
                if join(tuple(sorted(keep))):
                    return True
        return False

    return any(join(tuple(part for pair in pairing for part in pair)) for pairing in product(*choices))


def run(profile):
    stats = Counter()
    root_width = PROFILES[profile][0]
    for partial, root, outside in root_cuts(profile, stats):
        for adj in completions(partial, outside):
            stats['graphs'] += 1
            degrees = [row.bit_count() for row in adj]
            good = X_MASK | mask_of(v for v in OTHER if degrees[v] in (3, 5))
            choices = [(root,)]
            for mark in X[1:]:
                maximum_x = 4 if root_width == 5 and root & (1 << mark) else 5
                options = tuple(s for s in terminal_options(adj, degrees, mark, maximum_x=maximum_x)
                                if not (root & (1 << mark) or s & 1) or (s & root & good).bit_count() <= 2)
                if not options:
                    stats['terminal'] += 1
                    break
                choices.append(options)
            else:
                count = 0
                for supports in compatible_supports(choices, good):
                    count += 1
                    if discarded_pairing(adj, supports, good):
                        raise ValueError(f'Compatible low grouping at {profile}: {adj}, {supports}')
                stats['high_assignments'] += count
                stats['witness_cut' if count else 'overlap'] += 1
    actual = tuple(stats[key] for key in COUNTS)
    if actual != EXPECTED[profile]:
        raise ValueError(f'Unexpected counts at {profile}: {dict(stats)}')
    print(json.dumps(dict(profile=profile, **stats, survivors=0)), flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=PROFILES)
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else PROFILES:
        run(profile)
