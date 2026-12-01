"""Replay the four-X roots that select C, A+Q or two D."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

from Order67FourteenHighSevenXNoLowerFive import HIGH_DEGREES, c_domains, terminal_options
from Order67FourteenHighSevenXSoleVBroad import (
    Support, compatible, compatible_supports, make_row_maps, mask_of,
)
from Order67TerminalScreen import Projection, vertices


X = tuple(range(7))
X_MASK = (1 << 7) - 1
CHOSEN = (1, 2, 3, 4, 7, 8)
OUTSIDE = (0, 5, 6, 9, 10, 11, 12, 13)
OMITTED_POSITIVES = OUTSIDE[3:]
ROOTS = {
    'AC': (0, 0, 1), 'CC': (0, 2, 0), 'CS': (0, 0, 0), 'DC': (0, 1, 0),
    'AC:1': (1, 1, 0), 'RC:1': (1, 0, 0),
    'AQ': (0, 0, 0), 'DD': (0, 0, 0),
}
EXPECTED = {
    'AC': (1, 13070, 692, 21375, 21139, 236),
    'CC': (2, 101582, 2671, 25362, 25362, 0),
    'CS': (1, 13070, 692, 21375, 21375, 0),
    'DC': (1, 56842, 2804, 47898, 47890, 8),
    'AC:1': (2, 165768, 8043, 327017, 326729, 297),
    'RC:1': (2, 32945, 1695, 107105, 107083, 22),
    'AQ': (1, 13070, 692, 21375, 21139, 104),
    'DD': (1, 18551, 524, 20167, 20034, 0),
}
EXPECTED_EXACT = {
    'AQ': (14322, 528, 0),
    'DD': (0, 3301, 162),
}


def cuts(profile, stats):
    types = profile.partition(':')[0]
    shortage, excess, slack = ROOTS[profile]
    root_mask = mask_of(CHOSEN)
    pure = mask_of(v for v, kind in zip(CHOSEN[4:], types) if kind in 'AC')
    other_label = mask_of(v for v, kind in zip(CHOSEN[4:], types) if kind in 'SQ')
    root = Support(root_mask, (root_mask & X_MASK) | pure, pure, other_label, slack)
    needs = (2,) * 4 + tuple(HIGH_DEGREES[k] for k in types)
    row_maps = make_row_maps('XXXX' + types)
    mask_options = tuple(tuple(mask_of(row) for row in combinations(range(6), size))
                         for size in range(3 + excess))
    for x_counts, generic_counts in product(combinations_with_replacement(range(3), 2),
                                            combinations_with_replacement(range(3 + excess), 5)):
        crossing = (2, *x_counts, *generic_counts)
        if sum(max(0, 2 - d) for d in crossing) != shortage:
            continue
        if sum(max(0, d - 2) for d in crossing) != excess:
            continue
        stats['row_patterns'] += 1
        blocks = []
        for at in range(len(OUTSIDE)):
            if at in (0, 1, 3) or crossing[at] != crossing[at - 1]:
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


def complete_generics(adjacency):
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


def completions(adjacency):
    missing_x = tuple(v for v in OUTSIDE[:3] if adjacency[v].bit_count() < 2)
    if not missing_x:
        yield from complete_generics(adjacency)
        return
    # Shortage at most one leaves a unique missing X edge, whose other end is generic.
    mark, = missing_x
    for v in OMITTED_POSITIVES:
        if adjacency[mark] & adjacency[v]:
            continue
        adjacency[mark] |= 1 << v
        adjacency[v] |= 1 << mark
        yield from complete_generics(adjacency)
        adjacency[mark] ^= 1 << v
        adjacency[v] ^= 1 << mark


def screen_assignment(profile, adjacency, degrees, supports, stats):
    domains = c_domains(degrees, supports)
    if not all(domains):
        raise ValueError(f'Unexpected empty low-count domain for {profile}: {adjacency}')
    # Each selected label is fixed by the support assignment.
    foreign = sum(2 + sum(8 - domains[v][0] for v in vertices(s.mask)) for s in supports)
    chosen_c = any(degrees[v] == 5 for s in supports for v in vertices(s.c))
    if foreign >= 34 and chosen_c:
        stats['c_bound_rejections'] += 1
        return
    if profile not in EXPECTED_EXACT:
        raise ValueError(f'Unexpected support assignment for {profile}: {adjacency}, {supports}')
    if foreign >= 34:
        domains = [tuple(c for c in domain if degree != 5 or c != 6)
                   for degree, domain in zip(degrees, domains)]
    if not all(domains):
        return
    chosen = tuple(s.mask for s in supports)
    fixed = tuple(domain[0] if len(domain) == 1 else -1 for domain in domains)
    projection = Projection(adjacency, fixed, chosen)
    for lows in product(*domains):
        verdict, _ = projection.classify(lows, foreign_cover=True)
        if verdict == 'survives':
            raise ValueError(f'Unexpected survivor for {profile}: {adjacency}, {supports}, {lows}')
        stats[verdict] += 1


def run(profile):
    stats = Counter()
    for partial, root in cuts(profile, stats):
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
                    screen_assignment(profile, adjacency, degrees, supports, stats)
    census = ('row_patterns', 'column_normalized', 'cuts', 'graphs', 'no_local_terminal', 'c_bound_rejections')
    if tuple(stats[k] for k in census) != EXPECTED[profile]:
        raise ValueError(f'Unexpected census for {profile}: {dict(stats)}')
    exact_census = ('terminal', 'incidence', 'cover')
    if profile in EXPECTED_EXACT and tuple(stats[k] for k in exact_census) != EXPECTED_EXACT[profile]:
        raise ValueError(f'Unexpected exact census for {profile}: {dict(stats)}')
    print(json.dumps(dict(root=profile, **stats, survivors=0)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=ROOTS)
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else ROOTS:
        run(profile)
