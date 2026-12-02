"""Necessary rooted projections when one of six X chooses four A highs."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import json

from Order67FourteenHighSixXFourUsed import generic_rows
from Order67FourteenHighSixXSevenUsedOtherGradeNine import canonical, mask
from Order67TerminalScreen import ALL, Projection, RESIDUAL, vertices


X = tuple(range(6))
USED = tuple(range(6, 11))
Q = tuple(range(11, 14))
XM = mask(X)
UM = mask(USED)
POOL = XM | UM
ROOT = (1, 2, 6, 7, 8, 9)
ROOT_MASK = mask(ROOT)
OMITTED_X = (3, 4, 5)
RIGHT = (0, *OMITTED_X, 10, *Q)
LABELS = {'A': (10, 7), 'D': (10, 6), 'C': (11, 6), 'T': (10, 5)}
TYPE_BY_H = {3: ('A',), 4: ('D',), 5: ('C', 'T')}
COUNT_KEYS = ('typed', 'local', 'union', 'joint', 'auxiliary', 'foreign', 'remaining',
              'terminal', 'incidence', 'cover', 'survives')
EXPECTED = {
    'A': (6801, 1049, 731, 835, 20, 755, 60, 3988, 2772, 0, 0),
    'D': (3529, 310, 234, 246, 0, 246, 0, 0, 0, 0, 0),
    'C': (471, 174, 166, 178, 0, 178, 0, 0, 0, 0, 0),
    'T': (471, 36, 28, 28, 0, 28, 0, 0, 0, 0, 0),
}


def cuts():
    x_pairs = tuple(mask(pair) for pair in combinations(RIGHT[:5], 2))
    for rows in combinations_with_replacement(x_pairs, 2):
        targets = tuple(2 - sum(bool(row & (1 << v)) for row in rows) for v in RIGHT)
        for positives in generic_rows(RIGHT, (3, 3, 3, 3), targets):
            if tuple(sorted(positives)) != positives:
                continue
            cut = [0] * 14
            for v, row in zip(ROOT, (*rows, *positives)):
                cut[v] = row
                for w in vertices(row):
                    cut[w] |= 1 << v
            if canonical(cut, ROOT, OMITTED_X) and canonical(cut, ROOT, Q):
                yield cut


def graphs(cut):
    free = (10, *Q)
    pairs = tuple((v, w) for v, w in combinations(free, 2) if not cut[v] & cut[w])
    for subset in range(1 << len(pairs)):
        adj = cut.copy()
        for j in vertices(subset):
            v, w = pairs[j]
            if adj[v] & adj[w]:
                break
            adj[v] |= 1 << w
            adj[w] |= 1 << v
        else:
            for name in TYPE_BY_H.get(adj[10].bit_count(), ()):
                yield tuple(adj), name


def options(adj, names, mark):
    old = adj[mark]
    pool = POOL & ~(old | 1 << mark)
    for v in vertices(old):
        pool &= ~adj[v]
    candidates = (ROOT_MASK,) if mark == 0 else (old | mask(seq) for seq in combinations(vertices(pool), 4))
    for support in candidates:
        width = (support & XM).bit_count()
        if width < 2 or width > 4 or old & support != old:
            continue
        selected = tuple(vertices(support))
        if any(adj[v] & support for v in selected):
            continue
        grades = 10 * width + sum(LABELS[names[v - 6]][0] for v in selected if v >= 6)
        deficit = sum(8 - LABELS[names[v - 6]][1] for v in selected if v >= 6)
        if deficit > 4 or grades < 60:
            continue
        cross = tuple((adj[v] & support).bit_count() for v in vertices(ALL & ~support))
        shortage = sum(max(0, 2 - value) for value in cross)
        excess = sum(max(0, value - 2) for value in cross)
        allowance = min(4 - deficit - shortage, grades - 60 - excess)
        if allowance >= 0:
            yield support, allowance, deficit


def families(domains, good):
    marks = sorted(X, key=lambda v: len(domains[v]))
    assigned = []

    def visit(position, union):
        if position == 6:
            if union & UM == UM:
                yield tuple((support, allowance, deficit) for _, support, allowance, deficit in sorted(assigned))
            return
        mark = marks[position]
        for support, allowance, deficit in domains[mark]:
            for v, other, their_allowance, _ in assigned:
                overlap = (support & other & good).bit_count()
                if ((other & (1 << mark) and overlap > 2 + their_allowance) or
                    (support & (1 << v) and overlap > 2 + allowance)):
                    break
            else:
                assigned.append((mark, support, allowance, deficit))
                yield from visit(position + 1, union | support)
                assigned.pop()

    yield from visit(0, 0)


def optimistic_failure(projection, family):
    if not all(projection.domains):
        return 'auxiliary'
    lows = tuple(max(domain) for domain in projection.domains)
    b, grades, deficits = projection._support_values(lows)
    demand = sum(2 + deficit for _, _, deficit in family)
    for mark in USED:
        choices = tuple(projection._terminal_options(mark, b, lows, grades, deficits))
        if not choices:
            return 'auxiliary'
        if not any(n not in RESIDUAL or 5 * (n - support.bit_count()) - r + RESIDUAL[n] +
                   (14 - n) * (support & XM).bit_count() >= demand for n, support, r, _ in choices):
            return 'foreign'
    return 'remaining'


def census():
    counts = {name: Counter() for name in LABELS}
    total_cuts = 0
    for cut in cuts():
        total_cuts += 1
        for adj, name in graphs(cut):
            count = counts[name]
            count['typed'] += 1
            names = ('A',) * 4 + (name,)
            good = XM | mask(v for v in USED if names[v - 6] in 'AC')
            domains = tuple(tuple(options(adj, names, mark)) for mark in X)
            if not all(domains):
                continue
            count['local'] += 1
            union = 0
            for rows in domains:
                for support, _, _ in rows:
                    union |= support
            if union & UM != UM:
                continue
            count['union'] += 1
            for family in families(domains, good):
                count['joint'] += 1
                fixed = (8,) * 6 + tuple(LABELS[p][1] for p in names) + (-1,) * 3
                supports = tuple(support for support, _, _ in family)
                projection = Projection(adj, fixed, supports)
                status = optimistic_failure(projection, family)
                count[status] += 1
                if status == 'remaining':
                    for labels in projection.labels():
                        result, _ = projection.classify(labels, foreign_cover=True)
                        count[result] += 1
    return total_cuts, counts


if __name__ == '__main__':
    cuts_total, counts = census()
    if cuts_total != 2185:
        raise ValueError(f'Expected 2185 cuts, found {cuts_total}')
    print('cuts', cuts_total, flush=True)
    for name in LABELS:
        print(name, json.dumps(dict(counts[name]), sort_keys=True), flush=True)
        actual = tuple(counts[name][key] for key in COUNT_KEYS)
        if actual != EXPECTED[name]:
            raise ValueError(f'{name}: expected {EXPECTED[name]}, found {actual}')
