"""Necessary high projections for six X and six used positives of grade at least ten."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import argparse
import json
from typing import NamedTuple

from Order67FourteenHighSixXSevenUsedGradeTen import (
    XM, canonical, independent, mask, triangle_free_atlas, x_completions,
)
from Order67TerminalScreen import ALL, FLOOR, RESIDUAL, Projection, vertices


X = tuple(range(6))
ACTIVE = tuple(range(6, 12))
ACTIVE_MASK = mask(ACTIVE)
PASSIVE = (12, 13)
A, D, T, C = range(4)
TYPES = ((10, 7, 4), (10, 6, -1), (10, 5, -5), (11, 6, 4))


class Profile(NamedTuple):
    support: int
    width: int
    deficit: int
    raw_slack: int
    passive_shortage: int
    forced_old: int


class Row(NamedTuple):
    support: int
    low_allowance: int
    charge: int
    deficit: int
    width: int


def generic_shapes():
    shapes = set()
    for base in triangle_free_atlas(6):
        sets = tuple(s for s in range(1 << 6) if s.bit_count() >= 2 and independent(base, s))
        for i, q in enumerate(sets):
            for r in sets[i:]:
                expanded = tuple(row | ((1 << 6) if q & (1 << j) else 0) |
                                 ((1 << 7) if r & (1 << j) else 0)
                                 for j, row in enumerate(base)) + (q, r)
                shape, _ = canonical(expanded, labels=(0,) * 6 + (1, 1))
                shapes.add(shape)
    return tuple(sorted(shapes))


def automorphisms(adj):
    """Enumerate role-preserving automorphisms of a fixed generic shape."""
    degrees = tuple(row.bit_count() for row in adj)
    groups = defaultdict(list)
    for v, degree in enumerate(degrees):
        key = v >= 6, degree, tuple(sorted(degrees[i] for i in vertices(adj[v])))
        groups[key].append(v)
    groups = tuple(tuple(group) for group in groups.values())
    result = []
    for images in product(*(tuple(permutations(group)) for group in groups)):
        perm = [0] * 8
        for group, image in zip(groups, images):
            for source, target in zip(group, image):
                perm[source] = target
        if all(mask(perm[i] for i in vertices(adj[v])) == adj[perm[v]] for v in range(8)):
            result.append(tuple(perm[:6]))
    return tuple(result)


def passive_domain(h):
    return tuple(c for c in range(8)
                 if 6 <= h + c <= 10 or (h, c) in ((5, 6), (6, 5)))


def typed_shapes(base):
    h = tuple(row.bit_count() for row in base)
    passive = tuple(passive_domain(h[i]) for i in (6, 7))
    if not all(passive):
        return
    weights = tuple(min(4, 8 - max(domain)) for domain in passive)
    type_domains = tuple(tuple(i for i, (b, c, _) in enumerate(TYPES)
                               if h[j] <= b - c
                               and (i != T or all(base[k] & (1 << j) for k in (6, 7))))
                         for j in range(6))
    symmetries = automorphisms(base)
    seen = set()
    for types in product(*type_domains):
        profile = tuple(TYPES[i] for i in types)
        old = tuple(b - c - h[j] for j, (b, c, _) in enumerate(profile))
        if sum(old) > 12 or sum(old) % 2:
            continue
        low = tuple(c for _, c, _ in profile)
        old_weights = tuple(8 - c for c in low) + weights
        own = sum(baseline + sum(old_weights[v] for v in vertices(base[j]))
                  for j, (_, _, baseline) in enumerate(profile))
        budget = 106 - 48 - own
        if budget < 0:
            continue
        key = min(tuple(types[i] for i in perm) for perm in symmetries)
        if key in seen:
            continue
        seen.add(key)
        cap = (265 - 48 - sum(low) - sum(min(domain) for domain in passive)) // 4
        possible_elevens = types.count(C) + sum(
            any(h[i] + c == 11 for c in domain) for i, domain in zip((6, 7), passive))
        if possible_elevens <= 2:
            cap = min((cap, *(max(29, 27 + 2 * x) for t, x in zip(types, old) if t == C)))
        yield types, tuple(b for b, _, _ in profile), low, old, passive, budget, cap - 12


def aggregate_rows(base, grades, low, old):
    for count in range(1, 5):
        width = 6 - count
        for group in combinations(range(6), count):
            selected = mask(group)
            if not independent(base, selected) or any(old[i] > count for i in group):
                continue
            deficit = sum(8 - low[i] for i in group)
            raw_slack = sum(grades[i] - 10 for i in group)
            passive_shortage = sum(max(0, 2 - (base[i] & selected).bit_count()) for i in (6, 7))
            minimum_shortage = passive_shortage + sum(
                max(0, 2 - (base[i] & selected).bit_count() - min(old[i], width))
                for i in vertices(63 ^ selected))
            minimum_excess = sum(max(0, (base[i] & selected).bit_count() - 2)
                                 for i in vertices(255 ^ selected))
            if deficit + minimum_shortage > 4 or minimum_excess > raw_slack:
                continue
            forced_old = mask(i for i in group if old[i] == count)
            if forced_old.bit_count() <= 2:
                yield Profile(selected, width, deficit, raw_slack, passive_shortage, forced_old)


def aggregate_feasible(options, types, old, budget, deficit_cap):
    if not options:
        return False
    good = mask(i for i, label in enumerate(types) if label in (A, C))
    type_deficits = tuple(8 - TYPES[label][1] for label in types)
    need = tuple(max(1, x) for x in old)
    chosen = tuple(tuple(bool(row.support & (1 << j)) for j in range(6)) for row in options)
    empty = (0,) * 6

    def finish(available, left, counts, forced_counts, cost, deficit):
        if not available and left:
            return False
        options_by_label = tuple(tuple(j for j in available if chosen[j][i]) for i in range(6))
        min_cost = min((options[j].deficit + options[j].passive_shortage for j in available), default=0)
        min_deficit = min((options[j].deficit for j in available), default=0)
        max_count = max((options[j].support.bit_count() for j in available), default=0)

        @cache
        def visit(left, missing, forced_counts, cost, deficit):
            if not left:
                return not any(missing)
            cost_left, deficit_left = budget - cost, deficit_cap - deficit
            required_deficit = sum(a * b for a, b in zip(missing, type_deficits))
            if (left * min_cost > cost_left or left * min_deficit > deficit_left
                    or required_deficit > min(cost_left, deficit_left)
                    or sum(missing) > left * max_count
                    or any(n > left or n and not options_by_label[i] for i, n in enumerate(missing))):
                return False
            uncovered = tuple(i for i, n in enumerate(missing) if n)
            # Any covering multiset can put a row at the next missing label first.
            if uncovered:
                candidates = options_by_label[min(uncovered, key=lambda i: len(options_by_label[i]))]
            else:
                candidates = available
            for j in candidates:
                row = options[j]
                spent = cost + row.deficit + row.passive_shortage
                total_deficit = deficit + row.deficit
                if spent > budget or total_deficit > deficit_cap:
                    continue
                counts_after = tuple(a + bool(row.forced_old & (1 << i))
                                     for i, a in enumerate(forced_counts))
                if any(a > b for a, b in zip(counts_after, old)):
                    continue
                missing_after = tuple(max(0, a - b) for a, b in zip(missing, chosen[j]))
                if visit(left - 1, missing_after, counts_after, spent, total_deficit):
                    return True
            return False

        return visit(left, tuple(max(0, a - b) for a, b in zip(need, counts)),
                     forced_counts, cost, deficit)

    without_wide = tuple(i for i, row in enumerate(options) if row.width < 5)
    if finish(without_wide, 6, empty, empty, 0, 0):
        return True
    for i, row in enumerate(options):
        cost = row.deficit + row.passive_shortage
        if row.width != 5 or cost > budget or row.deficit > deficit_cap:
            continue
        compatible = tuple(j for j in without_wide if options[j].width < 4 and
                           not (options[j].width == 3 and row.support & options[j].support & good))
        forced = tuple(bool(row.forced_old & (1 << v)) for v in range(6))
        if finish(compatible, 5, chosen[i], forced, cost, row.deficit):
            return True
    return False


def local_domains(adj, options):
    domains = [[] for _ in X]
    for profile in options:
        generic = profile.support << 6
        for group in combinations(X, profile.width):
            x_mask = mask(group)
            support = generic | x_mask
            if any(adj[i] & support for i in group):
                continue
            crosses = tuple((adj[j] & support).bit_count() for j in vertices(ALL ^ support))
            shortage = sum(max(0, 2 - n) for n in crosses)
            excess = sum(max(0, n - 2) for n in crosses)
            allowance = min(4 - profile.deficit - shortage, profile.raw_slack - excess)
            if allowance < 0:
                continue
            for mark in vertices(XM ^ x_mask):
                if adj[mark] & ~support == 0:
                    domains[mark].append(Row(support, allowance,
                                             profile.deficit + profile.passive_shortage,
                                             profile.deficit, profile.width))
    return tuple(map(tuple, domains))


def joint_supports(domains, types, budget, cap):
    good = XM | mask(i + 6 for i, label in enumerate(types) if label in (A, C))
    order = tuple(sorted(X, key=lambda i: len(domains[i])))
    history = []

    def visit(n, used, cost, deficit, cover):
        if n == len(order):
            if used & ACTIVE_MASK == ACTIVE_MASK:
                yield tuple(row.support for _, row in sorted(history))
            return
        mark = order[n]
        for row in domains[mark]:
            next_cover = min(cover, 17 + 2 * row.width + row.deficit)
            if cost + row.charge > budget or deficit + row.deficit > next_cover:
                continue
            for i, other in history:
                common = (row.support & other.support & good).bit_count()
                if ((row.support & (1 << i) and common > 2 + row.low_allowance) or
                        (other.support & (1 << mark) and common > 2 + other.low_allowance)):
                    break
            else:
                history.append((mark, row))
                yield from visit(n + 1, used | row.support, cost + row.charge,
                                 deficit + row.deficit, next_cover)
                history.pop()

    yield from visit(0, 0, 0, 0, cap)


class AuxiliaryScreen:
    """Share graph and exact-label option tables across fixed X families."""

    def __init__(self, adj, active_low, domains):
        allowed = tuple(tuple(sorted({row.support for row in domain})) for domain in domains)
        self.projection = Projection(adj, (8,) * 6 + active_low + (0, 0), allowed)
        self.moves = {}
        self.labels = {}

    def move_shapes(self, mark, grade, low_spokes):
        key = mark, grade, low_spokes
        if key in self.moves:
            return self.moves[key]
        high_degree = self.projection.h[mark]
        result = []
        for index, kept, lost, extra, shortage in self.projection.mark_rows[mark]:
            t, support, _, pure_cost = self.projection.rows[index]
            orders = (12,) if mark < 6 else range(max(9, grade + lost, t), 14)
            for n in orders:
                moves = n - grade
                if lost > moves or t > high_degree + 2 * moves - lost:
                    continue
                retained = max(0, low_spokes - moves + lost)
                if t + retained > n:
                    continue
                excess = extra + max(0, kept + retained - 2)
                ordinary = 17 * n - 134 - pure_cost - excess
                raw = 5 * (n - t) - excess - FLOOR[n]
                cap = 5 * n + 28 + t - retained - FLOOR[n]
                if ordinary >= 0 and raw + 11 * t >= 0 and cap >= shortage:
                    result.append((index, support, n, retained, ordinary, raw, cap, shortage))
        self.moves[key] = tuple(result)
        return self.moves[key]

    def exact_options(self, low):
        if low in self.labels:
            return self.labels[low]
        b, grades, deficits = self.projection._support_values(low)
        auxiliary = {}
        root_options = {}
        for mark in (*range(6, 14), *X):
            grade = b[mark]
            if grade < 7:
                continue
            options = []
            for index, support, n, retained, ordinary, raw, cap, shortage in self.move_shapes(mark, grade, low[mark]):
                remaining_slack = min(ordinary, raw + grades[index])
                remaining_cap = cap - deficits[index]
                if remaining_slack >= 0 and remaining_cap >= shortage:
                    exclusive = max(0, retained - min(remaining_cap, remaining_slack + shortage))
                    options.append((n, support, retained, exclusive))
            if not options:
                self.labels[low] = None
                return None
            if mark >= 6:
                auxiliary[mark] = tuple(options)
            else:
                grouped = defaultdict(list)
                for option in options:
                    grouped[option[1]].append(option)
                root_options[mark] = grouped
        self.labels[low] = auxiliary, root_options
        return self.labels[low]

    def classify(self, low, supports):
        indexed = self.exact_options(low)
        if indexed is None:
            return 'terminal'
        auxiliary, roots = indexed
        options = {**auxiliary, **{i: roots[i].get(support, ()) for i, support in enumerate(supports)}}
        if not all(options.values()):
            return 'terminal'
        incidence = sum(low)
        while True:
            exclusive = {v: min(option[3] for option in rows) for v, rows in options.items()}
            if incidence + 4 * sum(exclusive.values()) > 265:
                return 'incidence'
            changed = False
            for mark, rows in options.items():
                retained_rows = []
                for n, support, retained, bound in rows:
                    if n in RESIDUAL:
                        demand = sum(max(0, count - (14 - n) * bool(support & (1 << v)))
                                     for v, count in exclusive.items() if v != mark)
                        cover = 5 * (n - support.bit_count()) - retained + RESIDUAL[n]
                        if demand > cover:
                            continue
                    retained_rows.append((n, support, retained, bound))
                if not retained_rows:
                    return 'cover'
                if len(retained_rows) != len(rows):
                    options[mark] = retained_rows
                    changed = True
            if not changed:
                return 'survives'


def verify_residue(adj, low, supports, census):
    degree = tuple(row.bit_count() for row in adj)
    assert all(low[v] == 8 and degree[v] == 2 and not adj[v] & XM for v in X)
    assert all((degree[v] + low[v], low[v]) in ((10, 7), (10, 6)) for v in ACTIVE)
    assert all(not adj[v] & XM for v in PASSIVE) and not adj[12] & (1 << 13)
    d_count = sum(low[v] == 6 for v in ACTIVE)
    widths = tuple((support & XM).bit_count() for support in supports)
    if widths == (3,) * 6:
        assert d_count == 0
        opposite = supports[0] & XM
        first = XM ^ opposite
        assert first.bit_count() == opposite.bit_count() == 3 and first & 1
        a_first = supports[0] & ACTIVE_MASK
        a_other = ACTIVE_MASK ^ a_first
        assert a_first.bit_count() == a_other.bit_count() == 3
        for own, other, active in ((first, opposite, a_first), (opposite, first, a_other)):
            missing = set()
            for x in vertices(own):
                assert supports[x] == other | active
                assert adj[x].bit_count() == 2 and adj[x] & active == adj[x]
                missing.add(active ^ adj[x])
            assert missing == {1 << a for a in vertices(active)}
            for a in vertices(active):
                assert (adj[a] & own).bit_count() == 2 and adj[a] & XM == adj[a] & own
        census['width-three'] += 1
    else:
        assert widths == (4,) * 6
        for i in X:
            (other,) = vertices(XM & ~(supports[i] | (1 << i)))
            assert supports[i] == supports[other] and adj[i] == supports[i] & ACTIVE_MASK
        for v in ACTIVE:
            assert (adj[v] & XM).bit_count() == 2 and not adj[v] & ACTIVE_MASK
        if any(degree[v] + low[v] == 11 for v in PASSIVE):
            smaller, eleven = sorted((degree[v], low[v]) for v in PASSIVE)
            assert d_count == 2 and eleven == (6, 5) and smaller[0] == 2 and smaller[1] in (5, 6, 7)
            assert 72 + 4 * 4 + 18 + 2 > 106
            census[f'passive-eleven-{smaller[1]}'] += 1
        else:
            passive_charge = sum(degree[v] * min(4, 8 - low[v]) for v in PASSIVE)
            assert 108 - 5 * d_count + passive_charge > 106
        census[f'width-four-{d_count}-D'] += 1


def replay(progress=False):
    assert len(triangle_free_atlas(6)) == 38
    counts = Counter()
    residues = Counter()
    remaining_graphs = set()
    remaining_families = set()
    for base in generic_shapes():
        counts['generic'] += 1
        for types, grades, low, old, passives, budget, cap in typed_shapes(base):
            counts['typed'] += 1
            options = tuple(aggregate_rows(base, grades, low, old))
            if not aggregate_feasible(options, types, old, budget, cap):
                continue
            counts['aggregate'] += 1
            # The shared decoder allows seven external labels. The first
            # passive has quota zero, so neither passive can receive a stub.
            for adj in x_completions(base, (*old, 0)):
                counts['graphs'] += 1
                domains = local_domains(adj, options)
                if not all(domains):
                    continue
                counts['local'] += 1
                screen = None
                for supports in joint_supports(domains, types, budget, cap):
                    counts['joint'] += 1
                    if screen is None:
                        screen = AuxiliaryScreen(adj, low, domains)
                    for passive_low in product(*passives):
                        labels = (8,) * 6 + low + passive_low
                        status = screen.classify(labels, supports)
                        counts[status] += 1
                        if status == 'survives':
                            verify_residue(adj, labels, supports, residues)
                            remaining_graphs.add(adj)
                            remaining_families.add((adj, low, supports))
        if progress and counts['generic'] % 100 == 0:
            print(dict(counts), flush=True)

    expected = {'generic': 2020, 'typed': 450821, 'aggregate': 239, 'graphs': 28941,
                'local': 837, 'joint': 1464, 'terminal': 2843, 'incidence': 30261,
                'cover': 1530, 'survives': 2360}
    expected_residues = {'width-three': 9, 'width-four-0-D': 675, 'width-four-1-D': 639,
                         'width-four-2-D': 980, 'width-four-3-D': 42, 'width-four-4-D': 15,
                         'passive-eleven-5': 15, 'passive-eleven-6': 15, 'passive-eleven-7': 15}
    assert dict(counts) == expected, counts
    assert dict(residues) == expected_residues, residues
    assert len(remaining_graphs) == len(remaining_families) == 159
    return {'counts': dict(counts), 'residues': dict(residues), 'remaining_graphs': len(remaining_graphs)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--progress', action='store_true')
    args = parser.parse_args()
    print(json.dumps(replay(args.progress), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
