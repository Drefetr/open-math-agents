"""Rooted high census for the other one-passive one- and two-grade-nine cases."""

from collections import Counter
import argparse
from itertools import combinations, combinations_with_replacement, product
import json


import Order67FourteenHighSixXSevenUsedMixedGradeNine as common


X, XM, Q, USED, ALL = common.X, common.XM, common.Q, common.USED, common.ALL
vertices = common.vertices


def mask(indices):
    return sum(1 << v for v in indices)


def setup(mode):
    narrow = mode.endswith('narrow')
    sole_s = mode == 'one-s'
    two = mode.startswith('two-r')
    labels = {6: (11, 6), 7: (9, 6 if sole_s else 7)}
    if two:
        labels[8] = (9, 7)
    left_gen = (6, 7)
    if narrow:
        a = 9 if two else 8
        labels[a] = (10, 7)
        left_gen += (a,)
    left = (*range(1, 4 if narrow else 5), *left_gen)
    right = tuple(v for v in range(14) if v not in left)
    unknown = tuple(v for v in range(6, Q) if v not in labels)
    return labels, left_gen, left, right, unknown


def cut_rows(right, x_rows, left_gen, degrees, weak):
    demands = {v: 2 - (v == weak) - sum(bool(row & (1 << v)) for row in x_rows) for v in right}
    if min(demands.values()) < 0 or demands[Q] > len(left_gen):
        return

    def visit(i, gaps):
        p = left_gen[i]
        open_columns = tuple(v for v, need in gaps.items() if need)
        if i == len(left_gen) - 1:
            if len(open_columns) == degrees[p] and all(gaps[v] == 1 for v in open_columns):
                yield (mask(open_columns),)
            return
        compulsory = tuple(v for v in open_columns if gaps[v] == len(left_gen) - i)
        if len(compulsory) > degrees[p] or len(open_columns) < degrees[p]:
            return
        choices = tuple(v for v in open_columns if v not in compulsory)
        for extra in combinations(choices, degrees[p] - len(compulsory)):
            row = (*compulsory, *extra)
            next_gaps = dict(gaps)
            for v in row:
                next_gaps[v] -= 1
            for rest in visit(i + 1, next_gaps):
                yield (mask(row), *rest)

    yield from visit(0, demands)


def cuts(mode):
    labels, left_gen, left, right, unknown = setup(mode)
    pair_masks = tuple(mask(row) for row in combinations((v for v in right if v != Q), 2))
    degrees = {v: b - c for v, (b, c) in labels.items()}
    w = 6 - len(left_gen)
    weak_places = tuple(v for v in right if v != 0) if mode.endswith('broad') else (-1,)
    for x_rows in combinations_with_replacement(pair_masks, w):
        for weak in weak_places:
            for generic_rows in cut_rows(right, x_rows, left_gen, degrees, weak):
                adj = [0] * 14
                for v, row in zip(left, (*x_rows, *generic_rows)):
                    adj[v] = row
                    for t in vertices(row):
                        adj[t] |= 1 << v
                yield adj, weak


def canonical(adj, left, unknown):
    columns = [tuple(bool(adj[v] & (1 << w)) for w in left) for v in unknown]
    return all(a >= b for a, b in zip(columns, columns[1:]))


def completions(cut, weak, labels, unknown):
    extra_vertices = (*unknown, Q) + ((weak,) if weak >= 0 and weak not in (*unknown, Q) else ())
    pairs = [(v, w) for v, w in combinations(extra_vertices, 2)
             if not (cut[v] & cut[w]) and not (Q in (v, w) and (v in X or w in X))]
    for subset in range(1 << len(pairs)):
        adj = cut.copy()
        for j in vertices(subset):
            v, w = pairs[j]
            if adj[v] & adj[w]:
                break
            adj[v] |= 1 << w
            adj[w] |= 1 << v
        else:
            h = tuple(row.bit_count() for row in adj)
            if any(h[v] != 2 for v in X) or any(h[v] != b - c for v, (b, c) in labels.items()):
                continue
            types = tuple(common.TYPE_BY_HIGH.get(h[v], ()) for v in unknown)
            if not all(types):
                continue
            passives = tuple(c for c in range(8) if 6 <= h[Q] + c <= 10 or
                             (h[Q], c) in ((5, 6), (6, 5)))
            if not passives:
                continue
            for names in product(*types):
                extra = dict(zip(unknown, names))
                fixed = {**labels, **extra}
                profile = ((10, 8),) * 6 + tuple(fixed[v] for v in range(6, Q))
                low = tuple(c for _, c in profile)
                grades = tuple(b for b, _ in profile)
                base = sum(common.BASELINE[profile[v]] + h[v] * (8 - low[v])
                           for v in range(6, Q))
                w = min(4, 8 - max(passives))
                correction = sum(w - (8 - low[v]) for v in vertices(adj[Q]))
                yield tuple(adj), grades, low, 106 - 48 - base - correction


def rows(adj, grades, low, mark, root, only_narrow, broad):
    old = adj[mark]
    pool = ((1 << Q) - 1) & ~(old | 1 << mark)
    for v in vertices(old):
        pool &= ~adj[v]
    for extra in combinations(vertices(pool), 4):
        support = old | mask(extra)
        if mark == 0 and support != root:
            continue
        if any(adj[v] & support for v in vertices(support)):
            continue
        width = (support & XM).bit_count()
        if width < 2 or (broad and width == 5):
            continue
        if only_narrow and any(grades[v] == 9 for v in vertices(support)) and width != 3:
            continue
        grade = sum(grades[v] for v in vertices(support))
        deficit = sum(8 - low[v] for v in vertices(support))
        if grade < 60 or deficit > 4:
            continue
        cross = tuple((adj[v] & support).bit_count() for v in vertices(ALL & ~(support | 1 << mark)))
        shortage = sum(max(0, 2 - d) for d in cross)
        excess = sum(max(0, d - 2) for d in cross)
        allowance = min(4 - deficit - shortage, grade - 60 - excess)
        if allowance < 0:
            continue
        yield support


def replay(mode):
    labels, _, left, _, unknown = setup(mode)
    root = mask(left)
    narrow = mode.endswith("narrow")
    counts = Counter()
    for cut, weak in cuts(mode):
        counts["cuts"] += 1
        if not canonical(cut, left, unknown):
            continue
        counts["canonical"] += 1
        for adj, grades, low, budget in completions(cut, weak, labels, unknown):
            counts["typed"] += 1
            if budget < 0:
                continue
            counts["weighted"] += 1
            domains = tuple(tuple(rows(adj, grades, low, x, root, narrow, not narrow)) for x in X)
            if not all(domains):
                continue
            counts["local"] += 1
            available = 0
            for domain in domains:
                for support in domain:
                    available |= support
            if available & USED == USED:
                counts["union"] += 1
    return counts


EXPECTED = {
    "one-s": dict(cuts=15645, canonical=321, typed=30331, weighted=26068),
    "one-r-broad": dict(cuts=48450, canonical=956, typed=158943, weighted=124366),
    "one-r-narrow": dict(cuts=113960, canonical=7217, typed=91258, weighted=85344, local=831),
    "two-r-broad": dict(cuts=48450, canonical=3234, typed=78908, weighted=77743),
    "two-r-narrow": dict(cuts=113960, canonical=23225, typed=59769, weighted=59769, local=372),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", choices=tuple(EXPECTED))
    args = parser.parse_args()
    modes = (args.mode,) if args.mode is not None else EXPECTED
    for mode in modes:
        counts = replay(mode)
        if counts != EXPECTED[mode]:
            raise ValueError(f"{mode}: expected {EXPECTED[mode]}, found {dict(counts)}")
        print(mode, json.dumps(dict(counts), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
