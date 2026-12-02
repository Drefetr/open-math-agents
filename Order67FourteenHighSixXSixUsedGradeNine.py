"""Rooted high cuts for six X, six used positives, and a used grade nine."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

from Order67FourteenHighSixXSevenUsedMixedGradeNine import BASELINE, TYPE_BY_HIGH
from Order67FourteenHighSixXSevenUsedOtherGradeNine import canonical, mask
from Order67TerminalScreen import ALL, vertices


X = tuple(range(6))
USED = tuple(range(6, 12))
PASSIVES = (12, 13)
XM = mask(X)
USED_MASK = mask(USED)
CHOSEN_POOL = XM | USED_MASK
C, R = 6, 7


def settings(mode):
    narrow = mode.endswith('narrow')
    labels = {C: (11, 6), R: (9, 6 if mode == 'one-s' else 7)}
    fixed_left = (C, R)
    second_r = mode == 'two-r-narrow'
    if second_r:
        labels[8] = (9, 7)
    if narrow:
        a = 9 if second_r else 8
        fixed_left += (a,)
        labels[a] = (10, 7)
    left = (*range(1, 4 if narrow else 5), *fixed_left)
    right = tuple(v for v in range(14) if v not in left)
    unknown = tuple(v for v in USED if v not in labels)
    return fixed_left, labels, left, right, unknown, second_r


def root_rows(fixed, labels, right, weak, x_rows, second_r):
    demands = {v: 2 - (v == weak) - sum(bool(row & (1 << v)) for row in x_rows) for v in right}
    if min(demands.values()) < 0:
        return

    def visit(j, gaps):
        vertex = fixed[j]
        grade, spokes = labels[vertex]
        degree = grade - spokes
        rows_left = len(fixed) - j
        candidates = tuple(v for v, want in gaps.items() if want)
        if any(gaps[v] > rows_left for v in candidates):
            return
        required = tuple(v for v in candidates if gaps[v] == rows_left)
        without_passives = second_r and vertex == R
        if len(required) > degree or (without_passives and any(v in PASSIVES for v in required)):
            return
        pool = tuple(v for v in candidates if v not in required and
                     (not without_passives or v not in PASSIVES))
        for extra in combinations(pool, degree - len(required)):
            row = (*required, *extra)
            if rows_left == 1:
                yield (mask(row),)
            else:
                remaining = dict(gaps)
                for v in row:
                    remaining[v] -= 1
                for suffix in visit(j + 1, remaining):
                    yield (mask(row), *suffix)

    yield from visit(0, demands)


def cuts(mode):
    fixed, labels, left, right, _, second_r = settings(mode)
    pairs = tuple(mask(row) for row in combinations((v for v in right if v not in PASSIVES), 2))
    weak_positions = tuple(v for v in right if v != 0) if mode.endswith('broad') else (-1,)
    for x_rows in combinations_with_replacement(pairs, 6 - len(fixed)):
        for weak in weak_positions:
            for rows in root_rows(fixed, labels, right, weak, x_rows, second_r):
                cut = [0] * 14
                for v, row in zip(left, (*x_rows, *rows)):
                    cut[v] = row
                    for j in vertices(row):
                        cut[j] |= 1 << v
                yield cut, weak


def completions(cut, weak, labels, unknown):
    omitted = (*unknown, *PASSIVES)
    if weak >= 0 and weak not in omitted:
        omitted += (weak,)
    pairs = [(v, w) for v, w in combinations(omitted, 2)
             if not (v in PASSIVES and w in PASSIVES) and
             not ((v in X and w in PASSIVES) or (w in X and v in PASSIVES)) and
             not (cut[v] & cut[w])]
    for subset in range(1 << len(pairs)):
        adj = cut.copy()
        for index in vertices(subset):
            v, w = pairs[index]
            if adj[v] & adj[w]:
                break
            adj[v] |= 1 << w
            adj[w] |= 1 << v
        else:
            high_degrees = tuple(row.bit_count() for row in adj)
            if any(high_degrees[v] != 2 for v in X) or any(
                    high_degrees[v] != grade - spokes for v, (grade, spokes) in labels.items()):
                continue
            domains = tuple(TYPE_BY_HIGH.get(high_degrees[v], ()) for v in unknown)
            if not all(domains):
                continue
            passive_domains = tuple(tuple(c for c in range(8) if 6 <= degree + c <= 10 or
                                          (degree, c) in ((5, 6), (6, 5)))
                                    for degree in (high_degrees[v] for v in PASSIVES))
            if not all(passive_domains):
                continue
            weights = tuple(min(4, 8 - max(options)) for options in passive_domains)
            for assigned in product(*domains):
                known = {**labels, **dict(zip(unknown, assigned))}
                profile = ((10, 8),) * len(X) + tuple(known[v] for v in USED)
                grades = tuple(grade for grade, _ in profile)
                low = tuple(spokes for _, spokes in profile)
                base = sum(BASELINE[profile[v]] + high_degrees[v] * (8 - low[v]) for v in USED)
                correction = sum(weight - (8 - low[p]) for q, weight in zip(PASSIVES, weights)
                                 for p in vertices(adj[q]))
                yield tuple(adj), grades, low, 106 - 48 - base - correction


def rows(adj, grades, low, mark, root, narrow):
    old = adj[mark]
    pool = CHOSEN_POOL & ~(old | 1 << mark)
    for v in vertices(old):
        pool &= ~adj[v]
    for extra in combinations(vertices(pool), 4):
        support = old | mask(extra)
        if mark == 0 and support != root:
            continue
        if any(adj[v] & support for v in vertices(support)):
            continue
        width = (support & XM).bit_count()
        if width < 2 or (width == 5 and not narrow):
            continue
        if narrow and width != 3 and any(grades[v] == 9 for v in vertices(support)):
            continue
        grade = sum(grades[v] for v in vertices(support))
        deficit = sum(8 - low[v] for v in vertices(support))
        if grade < 60 or deficit > 4:
            continue
        crossings = tuple((adj[v] & support).bit_count()
                          for v in vertices(ALL & ~(support | 1 << mark)))
        shortage = sum(max(0, 2 - value) for value in crossings)
        excess = sum(max(0, value - 2) for value in crossings)
        if deficit + shortage <= 4 and grade - excess >= 60:
            yield support


COUNTS = ('cuts', 'canonical', 'typed', 'weighted', 'local', 'union')
EXPECTED = {
    'one-s': (1860, 143, 15830, 15676, 0, 0),
    'one-r-broad': (5900, 459, 72768, 71296, 0, 0),
    'one-r-narrow': (31100, 6580, 86406, 85866, 1182, 0),
    'two-r-narrow': (7080, 3836, 13794, 13794, 363, 0),
}


def replay(mode):
    _, labels, left, _, unknown, _ = settings(mode)
    narrow = mode.endswith('narrow')
    root = mask(left)
    counts = Counter()
    for cut, weak in cuts(mode):
        counts['cuts'] += 1
        if not canonical(cut, left, unknown):
            continue
        counts['canonical'] += 1
        for adj, grades, low, budget in completions(cut, weak, labels, unknown):
            counts['typed'] += 1
            if budget < 0:
                continue
            counts['weighted'] += 1
            domains = tuple(tuple(rows(adj, grades, low, x, root, narrow)) for x in X)
            if not all(domains):
                continue
            counts['local'] += 1
            union = 0
            for choices in domains:
                for support in choices:
                    union |= support
            if union & USED_MASK == USED_MASK:
                counts['union'] += 1
    return tuple(counts[name] for name in COUNTS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', nargs='?', choices=tuple(EXPECTED))
    args = parser.parse_args()
    for mode in (args.mode,) if args.mode else EXPECTED:
        counts = replay(mode)
        if counts != EXPECTED[mode]:
            raise ValueError(f'{mode}: expected {EXPECTED[mode]}, found {counts}')
        print(mode, json.dumps(dict(zip(COUNTS, counts)), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
