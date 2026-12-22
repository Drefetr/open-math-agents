"""Grade-ten-or-eleven replay for six X, five used positives, and widths three and four."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json

from Order67FourteenHighSixXSevenUsedGradeTen import (
    canonical, independent, mask, triangle_free_atlas, x_completions,
)
from Order67TerminalScreen import ALL, Projection, vertices


X = range(6)
XM = 63
USED = tuple(range(6, 11))
UM = mask(USED)
PASSIVES = (11, 12, 13)
LABELS = ((10, 7, 4), (10, 6, -1), (11, 6, 4))
COUNTERS = ('generic', 'typed', 'aggregate', 'graphs', 'local', 'joint', 'terminal',
            'incidence', 'cover', 'survives')
EXPECTED = (2092, 146980, 112, 4308, 303, 290, 30085, 1586, 4, 0)


def shapes():
    result = set()
    for base in triangle_free_atlas(5):
        neighborhoods = tuple(s for s in range(1, 32) if independent(base, s))
        for passives in combinations_with_replacement(neighborhoods, 3):
            if sum(s.bit_count() == 1 for s in passives) > 1:
                continue
            graph = tuple(base[j] | mask(5 + i for i, row in enumerate(passives) if row & (1 << j))
                          for j in range(5)) + passives
            representative, _ = canonical(graph, labels=(0,) * 5 + (1,) * 3)
            result.add(representative)
    return tuple(sorted(result))


def symmetries(base):
    families = defaultdict(list)
    for i, row in enumerate(base):
        families[i >= 5, row.bit_count(), tuple(sorted(base[j].bit_count() for j in vertices(row)))].append(i)
    groups = tuple(families.values())
    for blocks in product(*(tuple(permutations(group)) for group in groups)):
        perm = [0] * 8
        for group, targets in zip(groups, blocks):
            for u, v in zip(group, targets):
                perm[u] = v
        if all(mask(perm[j] for j in vertices(base[i])) == base[perm[i]] for i in range(8)):
            yield tuple(perm[:5])


def typed(base):
    degrees = tuple(row.bit_count() for row in base)
    passive = tuple(tuple(c for c in range(8) if 6 <= h + c <= 10 or (h, c) == (5, 6))
                    for h in degrees[5:])
    options = tuple(tuple(i for i, (b, c, _) in enumerate(LABELS) if b - c >= h) for h in degrees[:5])
    if not all(options) or not all(passive):
        return
    perms = tuple(symmetries(base))
    weights = tuple(min(4, 8 - max(c)) for c in passive)
    for assignment in product(*options):
        types = tuple(LABELS[i] for i in assignment)
        old = tuple(b - c - h for (b, c, _), h in zip(types, degrees))
        old_sum = sum(old)
        if old_sum > 12 or old_sum % 2:
            continue
        low = tuple(c for _, c, _ in types)
        grades = tuple(b for b, _, _ in types)
        old_weight = tuple(8 - c for c in low) + weights
        own = sum(label[2] + sum(old_weight[j] for j in vertices(base[i]))
                  for i, label in enumerate(types))
        budget = 106 - 48 - own
        cap = (265 - 48 - sum(low) - sum(min(p) for p in passive)) // 4 - 12
        if budget < 0 or cap < 0 or any(tuple(assignment[j] for j in perm) < assignment for perm in perms):
            continue
        yield grades, low, old, passive, budget, cap


def coarse(base, grades, low, old):
    for count in (2, 3):
        width = 6 - count
        for group in combinations(range(5), count):
            support = mask(group)
            if not independent(base, support) or any(old[i] > count for i in group):
                continue
            deficit = sum(8 - low[i] for i in group)
            grade = sum(grades[i] - 10 for i in group)
            passive_shortage = sum(max(0, 2 - (base[i] & support).bit_count()) for i in (5, 6, 7))
            min_shortage = passive_shortage + sum(
                max(0, 2 - (base[i] & support).bit_count() - min(old[i], width))
                for i in vertices(31 ^ support))
            min_excess = sum(max(0, (base[i] & support).bit_count() - 2) for i in vertices(255 ^ support))
            forced = tuple(i in group and old[i] == count for i in range(5))
            if deficit + min_shortage <= 4 and grade >= min_excess and sum(forced) <= 2:
                yield support, width, deficit, passive_shortage, forced


def feasible(rows, old, budget, cap):
    need = tuple(max(1, n) for n in old)
    by_vertex = tuple(tuple(row for row in rows if row[0] & 1 << i) for i in range(5))
    if not all(by_vertex):
        return False
    min_charge = min(delta + shortage for _, _, delta, shortage, _ in rows)
    min_deficit = min(row[2] for row in rows)

    @cache
    def choose(left, needed, forced, remaining, deficit_left):
        if not left:
            return not any(needed)
        if (max(needed) > left or sum(needed) > 3 * left or remaining < left * min_charge
                or deficit_left < left * min_deficit):
            return False
        # Row order is immaterial here. Try a row covering a still-needed label first.
        waiting = tuple(i for i, demand in enumerate(needed) if demand)
        choices = by_vertex[min(waiting, key=lambda i: len(by_vertex[i]))] if waiting else rows
        for support, _, delta, shortage, fixed in choices:
            f = tuple(a + b for a, b in zip(fixed, forced))
            if any(a > b for a, b in zip(f, old)):
                continue
            missing = tuple(max(0, value - bool(support & (1 << i))) for i, value in enumerate(needed))
            if choose(left - 1, missing, f, remaining - delta - shortage, deficit_left - delta):
                return True
        return False

    return choose(6, need, (0,) * 5, budget, cap)


def local(adj, rows, grades):
    domains = [[] for _ in X]
    for group, width, delta, passive_shortage, _ in rows:
        generic = group << 6
        slack = sum(grades[i] - 10 for i in vertices(group))
        for subset in combinations(X, width):
            xm = mask(subset)
            chosen = xm | generic
            if any(adj[v] & chosen for v in subset):
                continue
            cross = tuple((adj[v] & chosen).bit_count() for v in vertices(ALL ^ chosen))
            shortage = sum(max(0, 2 - n) for n in cross)
            excess = sum(max(0, n - 2) for n in cross)
            allowance = min(4 - delta - shortage, slack - excess)
            if allowance < 0:
                continue
            for mark in vertices(XM ^ xm):
                if not adj[mark] & ~chosen:
                    domains[mark].append((chosen, allowance, delta + passive_shortage, delta, width))
    return domains


def joint(domains, grades, low, budget, cap):
    good = XM | mask(i + 6 for i, label in enumerate(zip(grades, low)) if label in ((10, 7), (11, 6)))
    order = sorted(X, key=lambda v: len(domains[v]))
    history = []

    def visit(j, union, remaining, d_total, bound):
        if j == 6:
            if union & UM == UM:
                yield tuple(row[0] for _, row in sorted(history))
            return
        mark = order[j]
        for row in domains[mark]:
            support, allowance, charge, delta, width = row
            after_bound = min(bound, 17 + 2 * width + delta)
            if charge > remaining or d_total + delta > after_bound:
                continue
            for peer, old in history:
                common = (support & old[0] & good).bit_count()
                if ((support & 1 << peer and common > 2 + allowance)
                        or (old[0] & 1 << mark and common > 2 + old[1])):
                    break
            else:
                history.append((mark, row))
                yield from visit(j + 1, union | support, remaining - charge, d_total + delta, after_bound)
                history.pop()

    yield from visit(0, 0, budget, 0, cap)


def replay(progress=False):
    counts = Counter()
    bases = shapes()
    for index, base in enumerate(bases, 1):
        counts['generic'] += 1
        for grades, low, old, passive, budget, cap in typed(base):
            counts['typed'] += 1
            rows = tuple(coarse(base, grades, low, old))
            if not feasible(rows, old, budget, cap):
                continue
            counts['aggregate'] += 1
            for adj in x_completions(base, (*old, 0, 0)):
                counts['graphs'] += 1
                domains = local(adj, rows, grades)
                if any(not domain for domain in domains):
                    continue
                counts['local'] += 1
                for supports in joint(domains, grades, low, budget, cap):
                    counts['joint'] += 1
                    known = (8,) * 6 + low
                    projection = Projection(adj, known + (-1,) * 3, supports)
                    for other in product(*passive):
                        c = known + other
                        status, _ = projection.classify(c, foreign_cover=True)
                        counts[status] += 1
        if progress and index % 100 == 0:
            print(json.dumps({'index': index, **counts}, sort_keys=True), flush=True)
    return tuple(counts[key] for key in COUNTERS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--progress', action='store_true')
    args = parser.parse_args()
    counts = replay(args.progress)
    if counts != EXPECTED:
        raise ValueError(f'Expected {EXPECTED}, found {counts}')
    print(json.dumps(dict(zip(COUNTERS, counts)), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
