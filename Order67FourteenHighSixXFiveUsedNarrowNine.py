"""Narrow grade-nine replays for six X, five used positives, and widths three and four."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

from Order67TerminalScreen import ALL, Projection, vertices
from Order67FourteenHighSixXSevenUsedGradeTen import mask


X = range(6)
X_MASK = 63
USED = (6, 7, 8, 9, 10)
USED_MASK = mask(USED)
PASSIVES = (11, 12, 13)
A, C, R = 6, 7, 8
LEFT = (1, 2, 3, A, C, R)
RIGHT = (0, 4, 5, 9, 10, *PASSIVES)
ROOT = mask(LEFT)
A_TYPE = (10, 7, 4)
C_TYPE = (11, 6, 4)
R_TYPE = (9, 7, -1)
OTHERS = (A_TYPE, (10, 6, -1), (10, 5, -5), C_TYPE)
COUNTERS = ('cuts', 'canonical', 'typed', 'budget', 'local', 'union', 'joint',
            'terminal', 'incidence', 'cover', 'survives')
EXPECTED = {
    1: (5950, 625, 10720, 10720, 752, 742, 742, 85258, 1492, 0, 0),
    2: (370, 196, 936, 936, 117, 117, 117, 14508, 117, 0, 0),
}


def cut_rows(m):
    x_choices = tuple(sorted(mask(pair) for pair in combinations(RIGHT[:5], 2)))
    r_choices = tuple(mask(pair) for pair in combinations(RIGHT[:5] if m == 2 else RIGHT, 2))
    for x_rows in combinations_with_replacement(x_choices, 3):
        x_cross = tuple(sum(bool(row & (1 << v)) for row in x_rows) for v in RIGHT)
        if max(x_cross) > 2:
            continue
        for r_row in r_choices:
            gap = tuple(2 - count - bool(r_row & (1 << v)) for count, v in zip(x_cross, RIGHT))
            if min(gap) < 0:
                continue
            required = tuple(v for v, n in zip(RIGHT, gap) if n == 2)
            pool = tuple(v for v, n in zip(RIGHT, gap) if n == 1)
            if len(required) > 3:
                continue
            for extra in combinations(pool, 3 - len(required)):
                a_row = mask((*required, *extra))
                c_row = mask(v for v, n in zip(RIGHT, gap) if n > bool(a_row & (1 << v)))
                assert c_row.bit_count() == 5
                cut = [0] * 14
                for v, row in zip(LEFT, (*x_rows, a_row, c_row, r_row)):
                    cut[v] = row
                    for w in vertices(row):
                        cut[w] |= 1 << v
                yield tuple(cut)


def sorted_columns(cut, m):
    # In a lex-max rectangle, each equal-role family is sorted on both sides.
    for family in ((4, 5), PASSIVES, (9, 10) if m == 1 else ()):
        values = tuple(cut[v] for v in family)
        if values != tuple(sorted(values)):
            return False
    return True


def grade_labels(cut, m):
    optional_endpoints = ((9, 10) if m == 1 else (10,)) + PASSIVES
    optional_edges = tuple((u, v) for u, v in combinations(optional_endpoints, 2)
                           if not cut[u] & cut[v] and not (u in PASSIVES and v in PASSIVES))

    def completions(index, adj):
        if index == len(optional_edges):
            yield tuple(adj)
            return
        yield from completions(index + 1, adj)
        u, v = optional_edges[index]
        if not adj[u] & adj[v]:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            yield from completions(index + 1, adj)
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

    for adj in completions(0, list(cut)):
        high = tuple(row.bit_count() for row in adj)
        passive_domains = tuple(tuple(c for c in range(8) if 6 <= high[v] + c <= 10
                                      or (high[v], c) in ((5, 6), (6, 5))) for v in PASSIVES)
        unknown = (9, 10) if m == 1 else (10,)
        domains = tuple(tuple(label for label in OTHERS if label[0] - label[1] == high[v])
                        for v in unknown)
        if not all(domains) or not all(passive_domains):
            continue
        for variants in product(*domains):
            types = (A_TYPE, C_TYPE, R_TYPE) + (() if m == 1 else (R_TYPE,)) + variants
            grades = (10,) * 6 + tuple(label[0] for label in types)
            low = (8,) * 6 + tuple(label[1] for label in types)
            # At X the chosen deficit already includes its old generic neighbors.
            own = sum(label[2] + (high[v] - (adj[v] & X_MASK).bit_count()) * (8 - label[1])
                      for v, label in zip(USED, types))
            for v, options in zip(PASSIVES, passive_domains):
                weight = min(4, 8 - max(options))
                own += sum(weight - (8 - low[u]) for u in vertices(adj[v]))
            budget = 106 - 48 - own
            cap = (265 - sum(low) - sum(min(domain) for domain in passive_domains)) // 4 - 12
            yield adj, grades, low, passive_domains, budget, cap


def local_domains(adj, grades, low):
    domains = [[] for _ in X]
    for positives_count in (2, 3):
        width = 6 - positives_count
        for generic in combinations(USED, positives_count):
            deficit = sum(8 - low[v] for v in generic)
            grade = width * 10 + sum(grades[v] for v in generic)
            if deficit > 4 or grade < 60 or (width != 3 and any(grades[v] == 9 for v in generic)):
                continue
            g_mask = mask(generic)
            if any(adj[v] & g_mask for v in generic):
                continue
            passive_shortage = sum(max(0, 2 - (adj[v] & g_mask).bit_count()) for v in PASSIVES)
            if deficit + passive_shortage > 4:
                continue
            for root_x in combinations(X, width):
                x_mask = mask(root_x)
                support = x_mask | g_mask
                if any(adj[v] & support for v in root_x):
                    continue
                cross = tuple((adj[v] & support).bit_count() for v in vertices(ALL ^ support))
                shortage = sum(max(0, 2 - n) for n in cross)
                excess = sum(max(0, n - 2) for n in cross)
                allowance = min(4 - deficit - shortage, grade - 60 - excess)
                if allowance < 0:
                    continue
                for mark in vertices(X_MASK ^ x_mask):
                    if (mark != 0 or support == ROOT) and not adj[mark] & ~support:
                        domains[mark].append((support, allowance, deficit + passive_shortage, deficit, width))
    return tuple(tuple(domain) for domain in domains)


def joint_rows(domains, grades, low, budget, cap):
    good = X_MASK | mask(u for u in USED if (grades[u], low[u]) in ((10, 7), (11, 6)))
    order = sorted(X, key=lambda mark: len(domains[mark]))
    chosen = []

    def visit(j, covered, cost, deficit, cap):
        if j == len(order):
            if covered & USED_MASK == USED_MASK:
                yield tuple(row[0] for _, row in sorted(chosen))
            return
        mark = order[j]
        for row in domains[mark]:
            support, allowance, charge, delta, width = row
            bound = min(cap, 17 + 2 * width + delta)
            if cost + charge > budget or deficit + delta > bound:
                continue
            for peer, previous in chosen:
                common = (support & previous[0] & good).bit_count()
                if ((support & (1 << peer) and common > 2 + allowance) or
                        (previous[0] & (1 << mark) and common > 2 + previous[1])):
                    break
            else:
                chosen.append((mark, row))
                yield from visit(j + 1, covered | support, cost + charge, deficit + delta, bound)
                chosen.pop()

    yield from visit(0, 0, 0, 0, cap)


def replay(m):
    counts = Counter()
    for cut in cut_rows(m):
        counts['cuts'] += 1
        if not sorted_columns(cut, m):
            continue
        counts['canonical'] += 1
        for adj, grades, low, passives, budget, cap in grade_labels(cut, m):
            counts['typed'] += 1
            if budget < 0 or cap < 0:
                continue
            counts['budget'] += 1
            domains = local_domains(adj, grades, low)
            if not all(domains):
                continue
            counts['local'] += 1
            union = 0
            for rows in domains:
                for support, _, _, _, _ in rows:
                    union |= support
            if union & USED_MASK != USED_MASK:
                continue
            counts['union'] += 1
            for supports in joint_rows(domains, grades, low, budget, cap):
                counts['joint'] += 1
                projection = Projection(adj, low + (-1,) * 3, supports)
                for other in product(*passives):
                    c = low + other
                    status, _ = projection.classify(c, foreign_cover=True)
                    counts[status] += 1
    return tuple(counts[key] for key in COUNTERS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('m', nargs='?', type=int, choices=tuple(EXPECTED))
    args = parser.parse_args()
    for m in (args.m,) if args.m is not None else EXPECTED:
        counts = replay(m)
        if counts != EXPECTED[m]:
            raise ValueError(f'{m} used R: expected {EXPECTED[m]}, found {counts}')
        print(m, json.dumps(dict(zip(COUNTERS, counts)), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
