"""Replay the zero-shortage four-X roots that select a C."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json

from Order67FourteenHighSevenXNoLowerFive import HIGH_DEGREES, c_domains, terminal_options
from Order67FourteenHighSevenXSoleVBroad import (
    Support, compatible, compatible_supports, make_row_maps, mask_of,
)
from Order67TerminalScreen import vertices


X = tuple(range(7))
X_MASK = (1 << 7) - 1
CHOSEN = (1, 2, 3, 4, 7, 8)
OUTSIDE = (0, 5, 6, 9, 10, 11, 12, 13)
OMITTED_POSITIVES = OUTSIDE[3:]
ROOTS = {'AC': (0, 1), 'CC': (2, 0), 'CS': (0, 0), 'DC': (1, 0)}
EXPECTED = {
    'AC': (1, 13070, 692, 21375, 21139, 236),
    'CC': (2, 101582, 2671, 25362, 25362, 0),
    'CS': (1, 13070, 692, 21375, 21375, 0),
    'DC': (1, 56842, 2804, 47898, 47890, 8),
}


def cuts(types, stats):
    excess, slack = ROOTS[types]
    root_mask = mask_of(CHOSEN)
    pure = mask_of(v for v, kind in zip(CHOSEN[4:], types) if kind in 'AC')
    other_label = mask_of(v for v, kind in zip(CHOSEN[4:], types) if kind in 'SQ')
    root = Support(root_mask, (root_mask & X_MASK) | pure, pure, other_label, slack)
    needs = (2,) * 4 + tuple(HIGH_DEGREES[k] for k in types)
    row_maps = make_row_maps('XXXX' + types)
    mask_options = tuple(tuple(mask_of(row) for row in combinations(range(6), size))
                         for size in range(3 + excess))
    for generic_crossings in combinations_with_replacement(range(2, 3 + excess), 5):
        if sum(generic_crossings) != 10 + excess:
            continue
        stats['row_patterns'] += 1
        crossing = (2, 2, 2, *generic_crossings)
        blocks = [[0], [1, 2]]
        for at in range(3, len(OUTSIDE)):
            if at == 3 or crossing[at] != crossing[at - 1]:
                blocks.append([])
            blocks[-1].append(at)
        previous = {b: a for block in blocks for a, b in zip(block, block[1:])}

        def fill(at, remaining, rows):
            if at == len(OUTSIDE):
                assert not any(remaining)
                stats['column_normalized'] += 1
                for transform in row_maps:
                    alternate = tuple(row for block in blocks for row in sorted(transform[rows[i]] for i in block))
                    if alternate < rows:
                        return
                adjacency = [0] * 14
                for v, row in zip(OUTSIDE, rows):
                    for i in vertices(row):
                        w = CHOSEN[i]
                        adjacency[v] |= 1 << w
                        adjacency[w] |= 1 << v
                stats['cuts'] += 1
                yield adjacency, root
                return
            minimum = rows[previous[at]] if at in previous else 0
            available = mask_of(i for i, required in enumerate(remaining) if required)
            for row in mask_options[crossing[at]]:
                if row < minimum or row & ~available:
                    continue
                after = tuple(d - bool(row & (1 << i)) for i, d in enumerate(remaining))
                if max(after) <= len(OUTSIDE) - at - 1:
                    yield from fill(at + 1, after, rows + (row,))

        yield from fill(0, needs, ())


def completions(adjacency):
    # The imposed cut saturates every X, so only omitted positives can gain edges.
    edges = tuple((u, v) for u, v in combinations(OMITTED_POSITIVES, 2)
                  if not adjacency[u] & adjacency[v])

    def fill(at):
        if at == len(edges):
            yield adjacency
            return
        u, v = edges[at]
        yield from fill(at + 1)
        if not adjacency[u] & adjacency[v]:
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
            yield from fill(at + 1)
            adjacency[u] ^= 1 << v
            adjacency[v] ^= 1 << u

    yield from fill(0)


def run(types):
    stats = Counter()
    for partial, root in cuts(types, stats):
        for adjacency in completions(partial):
            stats['graphs'] += 1
            degrees = tuple(row.bit_count() for row in adjacency)
            options = [(root,)]
            for mark in X[1:]:
                choices = tuple(s for s in terminal_options(adjacency, degrees, mark, 4, co_root_x=0)
                                if compatible(0, root, mark, s))
                if not choices:
                    stats['no_local_terminal'] += 1
                    break
                options.append(choices)
            else:
                for supports in compatible_supports(options):
                    domains = c_domains(degrees, supports)
                    if not all(domains):
                        raise ValueError(f'Unexpected empty low-count domain for {types}: {adjacency}')
                    minimum = tuple(min(domain) for domain in domains)
                    # Each selected label is fixed by the support assignment.
                    foreign = sum(2 + sum(8 - minimum[v] for v in vertices(s.mask)) for s in supports)
                    if foreign < 34 and sum(minimum) + 4 * foreign <= 265:
                        raise ValueError(f'Unexpected support assignment for {types}: {adjacency}, {supports}')
                    stats['weight_rejections'] += 1
    census = ('row_patterns', 'column_normalized', 'cuts', 'graphs', 'no_local_terminal', 'weight_rejections')
    if tuple(stats[k] for k in census) != EXPECTED[types]:
        raise ValueError(f'Unexpected census for {types}: {dict(stats)}')
    print(json.dumps(dict(root=types, **stats, survivors=0)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=ROOTS)
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else ROOTS:
        run(profile)
