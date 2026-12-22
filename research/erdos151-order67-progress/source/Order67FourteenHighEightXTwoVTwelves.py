"""Necessary high cuts for eight X and two V with every X terminal of order 12."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

from Order67FourteenHighSevenXTwoV import make_row_maps, mask_of
from Order67TerminalScreen import ALL, SIZE, Projection, vertices


X = tuple(range(8))
V = (8, 9)
GENERIC = tuple(range(10, SIZE))
X_MASK, V_MASK = mask_of(X), mask_of(V)
TYPE_DEGREE = dict(A=3, D=4, C=5)
DEGREE_TYPE = {degree: kind for kind, degree in TYPE_DEGREE.items()}
FIXED_LOWS = {3: 7, 4: 6, 5: 6}

# Chosen X, chosen V, chosen generic types, shortage, high excess.
PROFILES = {
    '6X': (6, 0, '', 4, 0),
    '5A': (5, 0, 'A', 3, 0),
    '5D': (5, 0, 'D', 2, 0),
    '5C': (5, 0, 'C', 2, 1),
    '4A': (4, 0, 'AA', 2, 0),
    '4C': (4, 1, 'C', 2, 0),
    '3A': (3, 1, 'AC', 1, 0),
}
BALANCE = {(x, z, types): (shortage, excess)
           for x, z, types, shortage, excess in PROFILES.values()}

# Row patterns, column-normalized cuts, cuts, completed graphs,
# graphs with pairwise local choices, complete compatible tuples.
EXPECTED = {
    '6X': (7, 134250, 304, 18655, 0, 0),
    '5A': (3, 170315, 1804, 12256, 0, 0),
    '5D': (1, 43285, 481, 1571, 0, 0),
    '5C': (1, 73140, 786, 1806, 0, 0),
    '4A': (1, 61935, 1571, 2380, 15, 15),
    '4C': (3, 50698, 2483, 11744, 0, 0),
    '3A': (1, 15360, 2826, 3945, 0, 0),
}
EXPECTED_WEIGHTED = {'4A': Counter(terminal=38, incidence=8, cover=51)}


def crossing_balance(counts):
    return sum(max(0, 2-n) for n in counts), sum(max(0, n-2) for n in counts)


def root_cuts(profile, counts, *, v_marks=V, generic=GENERIC,
              profiles=PROFILES, type_degree=TYPE_DEGREE):
    """Fix the root and enumerate cuts up to equal-label row/column permutations."""
    x, z, types, shortage, excess = profiles[profile]
    chosen = (*X[1:1+x], *v_marks[:z], *generic[:len(types)])
    support = mask_of(chosen)
    needs = (2,) * x + (1,) * z + tuple(type_degree[k] for k in types)
    groups = ((0,), X[x+1:], v_marks[z:], generic[len(types):])
    columns = sum(groups, ())
    row_maps = make_row_maps('X'*x+'V'*z+types)
    options = tuple(tuple(mask_of(c) for c in combinations(range(6), n)) for n in range(4))

    for outside_x, outside_v, outside_generic in product(
            combinations_with_replacement(range(3), len(groups[1])),
            combinations_with_replacement(range(2), len(groups[2])),
            combinations_with_replacement(range(4), len(groups[3]))):
        crossings = (2, *outside_x, *outside_v, *outside_generic)
        if crossing_balance(crossings) != (shortage, excess):
            continue
        assert sum(needs) == sum(crossings)
        blocks = []
        start = 0
        for group in groups:
            for index in range(start, start + len(group)):
                if index == start or crossings[index] != crossings[index-1]:
                    blocks.append([])
                blocks[-1].append(index)
            start += len(group)
        preceding = {b: a for block in blocks for a, b in zip(block, block[1:])}
        counts['row_patterns'] += 1

        def choose_columns(remaining, masks):
            index = len(masks)
            if index == len(columns):
                assert not any(remaining)
                counts['column_normalized'] += 1
                for transform in row_maps:
                    alternate = tuple(m for block in blocks for m in
                                      sorted(transform[masks[j]] for j in block))
                    if alternate < masks:
                        return
                counts['cuts'] += 1
                adjacency = [0] * SIZE
                for v, mask in zip(columns, masks):
                    for i in vertices(mask):
                        u = chosen[i]
                        adjacency[v] |= 1 << u
                        adjacency[u] |= 1 << v
                yield adjacency, support, columns
                return

            minimum = masks[preceding[index]] if index in preceding else 0
            available = mask_of(i for i, remaining_degree in enumerate(remaining) if remaining_degree)
            for mask in options[crossings[index]]:
                if mask < minimum or mask & ~available:
                    continue
                updated = tuple(n - bool(mask & (1 << i)) for i, n in enumerate(remaining))
                if max(updated) <= len(columns) - index - 1:
                    yield from choose_columns(updated, (*masks, mask))

        yield from choose_columns(needs, ())


def completions(adjacency, outside, *, v_marks=V):
    """Add only omitted–omitted edges, enforcing triangle freedom and fixed degrees."""
    target = {**dict.fromkeys(X, 2), **dict.fromkeys(v_marks, 1)}
    remaining = [target[v] - adjacency[v].bit_count() if v in target else -1
                 for v in range(SIZE)]
    edges = tuple((u, v) for u, v in combinations(outside, 2) if remaining[u] and remaining[v])

    def visit(index):
        if index == len(edges):
            if not any(remaining[v] for v in target):
                yield adjacency
            return
        u, v = edges[index]
        if all(remaining[w] <= 0 or any(w in edge for edge in edges[index+1:]) for w in (u, v)):
            yield from visit(index+1)
        if remaining[u] and remaining[v] and not adjacency[u] & adjacency[v]:
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
            for w in (u, v):
                if w in target:
                    remaining[w] -= 1
            yield from visit(index+1)
            for w in (u, v):
                if w in target:
                    remaining[w] += 1
            adjacency[u] ^= 1 << v
            adjacency[v] ^= 1 << u

    yield from visit(0)


def terminal_options(adjacency, degrees, mark):
    old = adjacency[mark]
    blocked = old | (1 << mark)
    for v in vertices(old):
        blocked |= adjacency[v]
    for four in combinations(vertices(ALL ^ blocked), 4):
        extra = mask_of(four)
        if any(adjacency[v] & extra for v in four):
            continue
        chosen = old | extra
        x = (chosen & X_MASK).bit_count()
        z = (chosen & V_MASK).bit_count()
        types = ''.join(sorted(DEGREE_TYPE.get(degrees[v], '?')
                               for v in vertices(chosen & ~(X_MASK | V_MASK))))
        balance = BALANCE.get((x, z, types))
        if balance is None:
            continue
        crossings = tuple((adjacency[v] & chosen).bit_count()
                          for v in vertices(ALL ^ chosen ^ (1 << mark)))
        if crossing_balance(crossings) == balance:
            yield chosen


def compatible(i, first, j, second, pure):
    # A co-selected mark contributes none of the common vertices as an old high.
    # Three common low-bare entrants in two swaps force an overfull low.
    return (not (first & (1 << j) or second & (1 << i))
            or (first & second & pure).bit_count() <= 2)


def compatible_supports(domains, pure):
    domains = list(domains)
    changed = True
    while changed:
        changed = False
        for i, j in permutations(X, 2):
            row = tuple(s for s in domains[i] if any(compatible(i, s, j, t, pure) for t in domains[j]))
            if not row:
                return
            if len(row) != len(domains[i]):
                domains[i] = row
                changed = True
    mark = min((i for i in X if len(domains[i]) > 1), key=lambda i: len(domains[i]), default=None)
    if mark is None:
        yield tuple(row[0] for row in domains)
        return
    for choice in domains[mark]:
        yield from compatible_supports(tuple((choice,) if i == mark else row
                                             for i, row in enumerate(domains)), pure)


def low_labels(degrees, supports):
    chosen = 0
    for support in supports:
        chosen |= support
    domains = [(8,)] * (len(X) + len(V))
    for v in GENERIC:
        h = degrees[v]
        if chosen & (1 << v):
            domains.append((FIXED_LOWS[h],))
        else:
            domains.append(tuple(c for c in range(8) if 6 <= h+c <= 11 and (h+c < 11 or c == 6)))
    yield from product(*domains)


def run(profile):
    counts, weighted = Counter(), Counter()
    for partial, root, outside in root_cuts(profile, counts):
        for adjacency in completions(partial, outside):
            counts['graphs'] += 1
            degrees = tuple(row.bit_count() for row in adjacency)
            if any(adjacency[v] & X_MASK and degrees[v] not in FIXED_LOWS for v in GENERIC):
                continue
            pure = X_MASK | V_MASK | mask_of(v for v in GENERIC if degrees[v] in (3, 5))
            domains = [(root,)]
            for mark in X[1:]:
                options = tuple(s for s in terminal_options(adjacency, degrees, mark)
                                if compatible(0, root, mark, s, pure))
                if not options:
                    break
                domains.append(options)
            else:
                counts['local'] += 1
                for supports in compatible_supports(domains, pure):
                    counts['compatible'] += 1
                    for labels in low_labels(degrees, supports):
                        outcome, weight = Projection(adjacency, labels, supports).classify(labels, foreign_cover=True)
                        assert outcome != 'survives', (profile, tuple(adjacency), supports, labels, weight)
                        weighted[outcome] += 1

    keys = ('row_patterns', 'column_normalized', 'cuts', 'graphs', 'local', 'compatible')
    actual = tuple(counts[key] for key in keys)
    assert actual == EXPECTED[profile], (profile, actual, EXPECTED[profile])
    assert weighted == EXPECTED_WEIGHTED.get(profile, Counter()), (profile, weighted)
    print(profile, dict(zip(keys, actual)), dict(weighted), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=(*PROFILES, 'all'), default='all')
    arguments = parser.parse_args()
    for profile in PROFILES if arguments.profile == 'all' else (arguments.profile,):
        run(profile)
