"""Replay the last seven-eight-spoke projections at independence twelve and thirteen."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from projection import (
    H, bits, compositions, has_high_family, has_low_cover, known_good, members,
    necessary_options, support_parameters,
)


W = tuple(range(7))
PAIRED = len(W)
MARKS = tuple(range(len(W), len(H)))
MARK_MASK = bits(MARKS)
CENSUS = {
    12: ({'shapes': 129069, 'optimistic': 575, 'typed': 5674128, 'survivors': 3289}, {0: 3273, 1: 16}),
    13: ({'shapes': 129069, 'optimistic': 466, 'typed': 4846964, 'survivors': 3171}, {0: 3155, 1: 16}),
}
JOINT_COUNTS = {12: 193, 13: 180}
FORMULAS = {
    12: {
        1091: (503, 815, 155565, 350934),
    },
    13: {
        997: (503, 815, 132267, 283232),
        1004: (260, 664, 75714, 158577),
        2121: (276, 862, 102621, 214850),
        2225: (275, 746, 86646, 181507),
        2226: (354, 845, 111054, 235961),
        2227: (197, 510, 53496, 110930),
        2675: (285, 675, 75477, 156521),
        2676: (285, 695, 78887, 163321),
        2782: (292, 984, 118182, 246677),
        2783: (503, 1305, 197662, 423667),
        2818: (489, 1002, 140884, 301127),
        2994: (338, 1291, 157340, 328608),
        3052: (336, 1294, 142083, 293435),
        3053: (336, 1330, 148543, 308135),
        3103: (525, 2226, 268471, 556496),
        3104: (471, 1916, 214076, 438721),
        3105: (525, 2360, 289211, 603899),
        3106: (558, 2487, 346341, 730855),
        3116: (494, 845, 125368, 269328),
    },
}


def skeletons(adj):
    degrees = tuple(mask.bit_count() for mask in adj)
    group = tuple(order for order in permutations(W)
                  if all(degrees[v] == degrees[order[v]] and
                         bits(order[w] for w in members(adj[v])) == adj[order[v]] for v in W))
    for j in (0, 1):
        for pairs in range((7 - j) // 2 + 1):
            total = 7 - j - 2 * pairs
            for attached in compositions(total, len(W)):
                high = tuple(d + count for d, count in zip(degrees, attached))
                if max(high) > 9 or any(tuple(attached[v] for v in order) < attached for order in group):
                    continue
                stabilizer = tuple(order for order in group if tuple(attached[v] for v in order) == attached)
                yield attached, pairs, j, high, stabilizer


def independent_outside(adj):
    for support in range(1 << len(W)):
        chosen = tuple(members(support))
        if any(support & adj[v] for v in chosen):
            continue
        omitted = tuple(members(((1 << len(W)) - 1) ^ support))
        crossings = tuple((adj[v] & support).bit_count() for v in omitted)
        yield chosen, omitted, crossings


def cap_tables(high, attachment, pairs, isolates, outside_supports):
    """Group high supports by their selected outside vertices and deficit ceilings."""
    maxima = {12: {}, 13: {}}
    twelves = defaultdict(dict)
    four_leaves = defaultdict(dict)
    thirteens = defaultdict(dict)
    min_deficit = tuple(max(1, h - 1) for h in high)

    def update(table, chosen, cutoff):
        if cutoff >= need and cutoff > table.get(chosen, -1):
            table[chosen] = cutoff

    for chosen, omitted, base_cross in outside_supports:
        k = len(chosen)
        need = sum(min_deficit[v] for v in chosen)
        outside_grade = sum(8 + high[v] for v in chosen)
        center_roles = tuple(v for v in chosen if attachment[v])
        center_short = sum(attachment[v] for v in chosen)
        for selected_attached in product(*(range(attachment[v] + 1) for v in omitted)):
            leaf_cross = sum(selected_attached)
            crossing = tuple(c + d for c, d in zip(base_cross, selected_attached))
            outside_short = sum(max(0, 2 - x) for x in crossing)
            excess = sum(max(0, x - 2) for x in crossing)
            base_short = center_short + 2 * (sum(attachment[v] for v in omitted) - leaf_cross) + outside_short
            for active_pairs in range(pairs + 1):
                leaves = leaf_cross + active_pairs
                marked_roles = (*center_roles, PAIRED) if active_pairs else center_roles
                for active_isolates in range(isolates + 1):
                    t = k + leaves + active_isolates
                    if not 6 <= t <= 13:
                        continue
                    shortage = base_short + 4 * pairs - 3 * active_pairs + 2 * (isolates - active_isolates)
                    available = outside_grade + 9 * leaves + 8 * active_isolates
                    if t <= 12:
                        update(maxima[12], chosen, min(available - 24 - 5 * t - excess, 4 + t - shortage))
                    update(maxima[13], chosen, min(available - 30 - 5 * t - excess, t - 2 - shortage))
                    if t == 7 and active_isolates == 0 and leaves >= 4:
                        allowance = min(available - 63 - excess, 7 - shortage)
                        for role in marked_roles:
                            update(twelves[role], chosen, allowance)
                            if leaves == 4:
                                update(four_leaves[role], chosen, allowance)
                    if t == 9 and k == 3 and leaves + active_isolates == 6 and active_isolates == isolates:
                        allowance = min(available - 78 - excess, 4 - shortage)
                        for role in marked_roles:
                            update(thirteens[role], chosen, allowance)
    return maxima, twelves, four_leaves, thirteens


def viable(c, counts_by_role, tables):
    """Apply the preliminary maximum and individual leaf tests to one labeling."""
    maxima, twelves, four_leaves, thirteens = tables
    deficits = tuple(8 - n for n in c)
    spent = {}

    def any_option(rows):
        for chosen, limit in rows.items():
            if chosen not in spent:
                spent[chosen] = sum(deficits[v] for v in chosen)
            if spent[chosen] <= limit:
                return True
        return False

    has12 = any_option(maxima[12])
    has13 = any_option(maxima[13])
    if not (has12 or has13):
        return False, False
    missing_twelve = tuple(role for role in counts_by_role if not any_option(twelves[role]))
    if not missing_twelve:
        return has12, has13
    # The preliminary census still allows one marked XIII at a singleton role.
    if not has13 or sum(counts_by_role[role] for role in missing_twelve) != 1:
        return False, False
    mark, = missing_twelve
    thirteenth = (any_option(thirteens[mark]) and
                  all(any_option(four_leaves[role]) for role in counts_by_role if role != mark))
    return False, thirteenth


def leaf_census(alpha):
    counts = Counter()
    cases = []
    for adj in triangle_free_atlas(len(W)):
        bare_roles = tuple((v, w) for v, w in combinations(W, 2) if adj[v] & (1 << w))
        outside_supports = tuple(independent_outside(adj))
        for attached, pairs, isolated, high, stabilizer in skeletons(adj):
            counts['shapes'] += 1
            domains = tuple(range(max(0, 6 - h), min(7, 9 - h) + 1) for h in high)
            if not all(domains):
                continue
            by_role = {v: attached[v] for v in W if attached[v]}
            if pairs:
                by_role[PAIRED] = 2 * pairs
            tables = cap_tables(high, attached, pairs, isolated, outside_supports)
            upper = tuple(max(domain) for domain in domains)
            if not viable(upper, by_role, tables)[alpha - 12]:
                continue
            counts['optimistic'] += 1
            for c in product(*domains):
                if any(tuple(c[v] for v in order) < c for order in stabilizer):
                    continue
                counts['typed'] += 1
                if viable(c, by_role, tables)[alpha - 12]:
                    counts['survivors'] += 1
                    cases.append((bare_roles, attached, pairs, isolated, c))
    return dict(counts), sorted(cases)


def check_census(alpha):
    counts, cases = leaf_census(alpha)
    isolate_counts = Counter(case[3] for case in cases)
    if (counts, isolate_counts) != CENSUS[alpha]:
        raise ValueError(f'Unexpected leaf census at independence {alpha}: {counts}, {dict(isolate_counts)}')
    print(f'Independence {alpha}: {counts}, isolate counts {dict(isolate_counts)}.', flush=True)

    joint = {}
    marks_only = 0
    for i, case in enumerate(cases):
        # The separate one-isolate proof excludes these mixed projections.
        if case[3]:
            continue
        neigh, c, domains = necessary_options(case, orders=(12,))
        if not has_high_family(domains, MARK_MASK):
            continue
        marks_only += 1
        parameters = tuple(support_parameters(neigh, c, sizes=range(alpha + 1)))
        good = known_good(neigh, c, parameters, domains, high=False, maximum_order=alpha)
        if has_high_family(domains, good):
            joint[i] = case

    remaining = {i: case for i, case in joint.items()
                 if has_low_cover(case, orders=(12,), maximum_order=alpha)}
    if len(joint) != JOINT_COUNTS[alpha] or remaining.keys() != FORMULAS[alpha].keys():
        raise ValueError(f'Unexpected overlap or coverage at independence {alpha}: {len(joint)}, {tuple(remaining)}')
    print(f'Independence {alpha}: {marks_only} leaf-only overlaps, {len(joint)} joint families and '
          f'{len(remaining)} low-cover residues.', flush=True)
    return remaining


def check_leaves(cases, alpha, backend):
    from incidence import solve_counted

    for i, case in cases.items():
        print(f'Leaf case {i}: {case}', flush=True)
        size = solve_counted(case, backend, private=True, orders=(12,), maximum_order=alpha)
        if size != FORMULAS[alpha][i]:
            raise ValueError(f'Unexpected formula dimensions at independence {alpha}, case {i}: {size}')
        print(f'{backend} UNSAT for leaf case {i}.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('alpha', type=int, choices=(12, 13))
    parser.add_argument('part', nargs='?', choices=('census', 'leaves'), default='leaves')
    parser.add_argument('--solver', choices=('cadical195', 'glucose42'), default='cadical195')
    args = parser.parse_args()
    cases = check_census(args.alpha)
    if args.part == 'leaves':
        check_leaves(cases, args.alpha, args.solver)


if __name__ == '__main__':
    main()
