"""High-cut replay for eight X, no lower eight, and no Y."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product

from Order67FourteenHighEightXTwoVTwelves import completions, root_cuts
from Order67FourteenHighSevenXNoLowerFive import (
    PureXProjection, c_domains, discarded_pairing, terminal_options,
)
from Order67FourteenHighSevenXSoleVBroad import Support, compatible, compatible_supports, mask_of
from Order67TerminalScreen import ALL, RESIDUAL, Projection, vertices

X, G = tuple(range(8)), tuple(range(8, 14))
X_MASK = mask_of(X)
TYPE = dict(A=(10, 7), C=(11, 6), D=(10, 6), F=(10, 4), Q=(10, 5), R=(9, 7), S=(9, 6))
DEGREES = {k: b - c for k, (b, c) in TYPE.items()}
FIXED_LOWS = {2: 7, 4: 6, 6: 4}


def rows():
    for positive in range(5):
        width = 6 - positive
        for names in combinations_with_replacement(TYPE, positive):
            surplus = sum(TYPE[k][0] - 10 for k in names)
            deficit = sum(8 - TYPE[k][1] for k in names)
            for shortage in range(5 - deficit):
                excess = surplus + deficit + shortage - 4
                if 0 <= excess <= surplus:
                    yield width, ''.join(sorted(names)), shortage, excess, 4 - deficit - shortage


ALL_ROWS = tuple(rows())
ROOTS = {f'{width}{kinds}:{shortage}': (width, 0, kinds, shortage, excess)
         for width, kinds, shortage, excess, slack in ALL_ROWS if width >= 4 and (width > 4 or 'C' not in kinds)}

# Row patterns, column-normalized cuts, cuts, completed graphs, local graphs,
# compatible support tuples, exact label tests by terminal/incidence/cover.
EXPECTED = {
    '6:4': (7, 51465, 147, 875394, 407, 9075, 132, 400, 0),
    '5A:3': (7, 162790, 1839, 991433, 3503, 40556, 15815, 6878, 228),
    '5D:2': (5, 102325, 1168, 239643, 430, 931, 1186, 696, 48),
    '5F:0': (1, 4515, 63, 1060, 0, 0, 0, 0, 0),
    '5Q:1': (2, 32945, 393, 24663, 0, 0, 0, 0, 0),
    '5C:1': (2, 32945, 393, 24663, 0, 0, 0, 0, 0),
    '5C:2': (5, 201400, 2204, 187896, 31, 92, 0, 0, 0),
    '4AA:2': (5, 237807, 5974, 297788, 6539, 5246, 0, 0, 0),
    '4AD:1': (2, 107292, 5258, 107392, 1471, 2078, 20661, 5743, 75),
    '4AQ:0': (1, 20204, 1041, 8428, 123, 123, 0, 0, 0),
    '4DD:0': (1, 28631, 778, 7139, 328, 1667, 0, 0, 0),
}


@lru_cache(maxsize=2)
def prepared_high_graph(adjacency):
    """The independent sets and generic support rows do not depend on X choices."""
    graph = Projection(adjacency, (-1,)*len(adjacency), ((),)*len(X))
    row_indices = {row[1]: index for index, row in enumerate(graph.rows)}

    @lru_cache(maxsize=None)
    def fixed_x_row(mark, support):
        cross = tuple((row & support).bit_count() for row in adjacency)
        kept = cross[mark]
        off_cross = tuple(cross[v] for v in vertices(ALL ^ support ^ (1 << mark)))
        excess = sum(max(0, d-2) for d in off_cross)
        shortage = sum(max(0, 2-d) for d in off_cross)
        return row_indices[support], kept, graph.h[mark]-kept, excess, shortage

    @lru_cache(maxsize=128)
    def support_values(labels):
        return graph._support_values(labels)

    return graph, fixed_x_row, support_values


class CachedProjection(Projection):
    def __init__(self, adjacency, fixed, x_supports):
        graph, fixed_x_row, support_values = prepared_high_graph(tuple(adjacency))
        self.adj, self.h, self.rows = graph.adj, graph.h, graph.rows
        self.fixed, self.x_supports, self.x_mask = fixed, x_supports, X_MASK
        self.domains = [domain if c < 0 else (c,) for c, domain in zip(fixed, graph.domains)]
        self.mark_rows = [tuple(fixed_x_row(v, m) for m in ((support,) if isinstance(support, int) else support))
                          for v, support in enumerate(x_supports)] + graph.mark_rows[len(X):]
        self._support_values = support_values


class CachedPureXProjection(PureXProjection, CachedProjection):
    pass


def generic_lower_bound(projection, domains, foreign):
    """Relax every unknown label upward while keeping each probed mark fixed."""
    c = tuple(max(d) for d in domains)
    b, grades, deficits = projection._support_values(c)
    exclusive = 0
    for mark in G:
        if len(domains[mark]) != 1 or b[mark] < 7:
            continue
        bounds = []
        for n, support, retained, bound in projection._terminal_options(mark, b, c, grades, deficits):
            if n in RESIDUAL:
                k = (support & X_MASK).bit_count()
                capacity = 5*(n-support.bit_count())-retained+RESIDUAL[n]+(14-n)*k
                if foreign > capacity:
                    continue
            bounds.append(bound)
        if not bounds:
            return None
        exclusive += min(bounds)
    return exclusive


def prefix_cover(adjacency, degrees, counts):
    """At width four, all selected generics have grade ten."""
    possible = [tuple(c for c in range(8) if 6 <= h+c <= 10) for h in degrees]

    @lru_cache(maxsize=None)
    def deficit(chosen):
        return sum(degrees[v]-2 for v in vertices(chosen))

    @lru_cache(maxsize=None)
    def permitted(mandatory, foreign):
        lows = [(8,)]*len(X) + [(10-degrees[v],) if mandatory & (1 << v) else possible[v] for v in G]
        if not all(lows):
            return False
        fixed = tuple(d[0] if len(d) == 1 else -1 for d in lows)
        projection = CachedProjection(adjacency, fixed, ((),)*len(X))
        other = generic_lower_bound(projection, lows, foreign)
        return other is not None and sum(map(min, lows)) + 4*(foreign+other) <= 265

    def admissible(current):
        mandatory = foreign = 0
        for options in current:
            required = ALL ^ X_MASK
            lowest = 7
            for option in options:
                chosen = option.mask & ~X_MASK
                required &= chosen
                lowest = min(lowest, 2 + deficit(chosen))
            mandatory |= required
            foreign += lowest
        if permitted(mandatory, foreign):
            return True
        counts['prefix_rejected'] += 1
        return False

    return admissible


def retained_spoke_cover(adjacency, supports, lows):
    """The lows outside the eight retained sets must hold all unavailable spokes."""
    assert all(option.slack == 0 for option in supports)
    shortages = [[0]*len(X) for _ in X]
    reachable = 0
    for mark, option in enumerate(supports):
        for vertex in vertices(ALL ^ option.mask ^ (1 << mark)):
            shortage = max(0, 2 - (adjacency[vertex] & option.mask).bit_count())
            if vertex in X:
                shortages[mark][vertex] = shortage
            elif shortage:
                reachable |= 1 << vertex
    total = sum(map(sum, shortages))
    duplicates = min(total//2, sum(min(shortages[i][j], shortages[j][i]) for i in X for j in range(i)))
    unavailable = sum(lows[v] for v in G if not reachable & (1 << v))
    return unavailable <= 9 + total + 3*duplicates


def run(profile, first, last):
    width, _, kinds, shortage, excess = ROOTS[profile]
    no_c = width == 4
    optimistic_cover = profile == '4AA:2'
    table = defaultdict(list)
    for peer_width, types, sigma, e, slack in ALL_ROWS:
        if peer_width > width or no_c and 'C' in types:
            continue
        degrees = tuple(sorted(DEGREES[k] for k in types))
        table[peer_width, degrees].append((sigma, e, slack, types.count('A'), types.count('C')))
    used_degrees = frozenset(d for _, degrees in table for d in degrees)
    cut_counts, counts = Counter(), Counter()
    root_good = mask_of(v for v, k in zip(G, kinds) if k in 'AC')
    root_alias = mask_of(v for v, k in zip(G, kinds) if k in 'QS')
    root_low_slack = next(slack for x, types, s, e, slack in ALL_ROWS
                          if (x, types, s, e) == (width, kinds, shortage, excess))
    cuts = root_cuts(profile, cut_counts, v_marks=(), generic=G, profiles=ROOTS, type_degree=DEGREES)
    for cut, (partial, root, outside) in enumerate(cuts, 1):
        if not first <= cut <= last:
            continue
        counts['cuts'] += 1
        root_option = Support(root, (root & X_MASK) | root_good, root_good, root_alias, root_low_slack)
        for adjacency in completions(partial, outside, v_marks=()):
            counts['graphs'] += 1
            if counts['graphs'] % 500000 == 0:
                print(profile, cut, dict(counts), flush=True)
            degrees = tuple(row.bit_count() for row in adjacency)
            if any(adjacency[v] & X_MASK and degrees[v] not in used_degrees for v in G):
                counts['degree'] += 1
                continue
            domains = [(root_option,)]
            for mark in X[1:]:
                bound = min(width, 10 - width + root_low_slack) if root & (1 << mark) else width
                options = terminal_options(adjacency, degrees, mark, bound, co_root_x=0, x_mask=X_MASK, table=table)
                choices = tuple(o for o in options if compatible(0, root_option, mark, o))
                if not choices:
                    counts['terminal'] += 1
                    break
                domains.append(choices)
            else:
                counts['local'] += 1
                optimistic_results = {}
                admissible = prefix_cover(adjacency, degrees, counts) if optimistic_cover else None
                for supports in compatible_supports(domains, admissible=admissible):
                    counts['compatible'] += 1
                    if counts['compatible'] % 50000 == 0:
                        print('compatible progress', profile, cut, dict(counts), flush=True)
                    labels = c_domains(degrees, supports, fixed_lows=FIXED_LOWS)
                    if no_c:
                        labels = [tuple(c for c in d if h + c != 11) for h, d in zip(degrees, labels)]
                    if not all(labels):
                        counts['empty_label'] += 1
                        continue
                    minima = tuple(min(d) for d in labels)
                    if optimistic_cover and not retained_spoke_cover(adjacency, supports, minima):
                        counts['retained_cover'] += 1
                        continue
                    guaranteed = tuple(2 + sum(8-minima[v] for v in vertices(o.mask)) for o in supports)
                    total = sum(guaranteed)
                    if sum(minima) + 4*total > 265:
                        counts['incidence'] += 1
                        continue
                    if any(total - f > 27 + 2*(o.mask & X_MASK).bit_count() for f,o in zip(guaranteed,supports)):
                        counts['cover'] += 1
                        continue
                    known_lows = tuple(d[0] if len(d) == 1 else -1 for d in labels)
                    optimistic_key = (known_lows, total if optimistic_cover else 0)
                    if optimistic_key not in optimistic_results:
                        projection = CachedProjection(adjacency, known_lows, ((),)*len(X))
                        if optimistic_cover:
                            other = generic_lower_bound(projection, labels, total)
                            optimistic_results[optimistic_key] = other is not None and sum(minima)+4*(total+other) <= 265
                        else:
                            optimistic_results[optimistic_key] = projection.optimistic_at(
                                tuple(v for v in G if known_lows[v] >= 0 and degrees[v] + known_lows[v] >= 7))
                    if not optimistic_results[optimistic_key]:
                        counts['optimistic_generic'] += 1
                        continue
                    if not discarded_pairing(adjacency, supports, tuple(max(d) for d in labels)):
                        counts['discarded'] += 1
                        continue
                    counts['exact_candidates'] += 1
                    for c in product(*labels):
                        verdict, weight = CachedPureXProjection(adjacency, c, supports, single_witness=True).classify(
                            c, foreign_cover=True)
                        counts['projection_' + verdict] += 1
                        if verdict == 'survives':
                            raise ValueError(('Unexpected survivor', profile, cut, tuple(adjacency), c, supports, weight))
        if counts['cuts'] % 100 == 0:
            print('progress', profile, cut, dict(counts), flush=True)
    if profile in EXPECTED and first == 1 and last >= cut_counts['cuts']:
        actual = (cut_counts['row_patterns'], cut_counts['column_normalized'], cut_counts['cuts'],
                  *(counts[k] for k in ('graphs', 'local', 'compatible',
                                       'projection_terminal', 'projection_incidence', 'projection_cover')))
        assert actual == EXPECTED[profile], (profile, actual, EXPECTED[profile])
        if optimistic_cover:
            assert (counts['prefix_rejected'], counts['retained_cover'], counts['discarded']) == (7055, 5142, 104)
    print('final', profile, dict(cut_counts), dict(counts), 'survivors=0', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=(*ROOTS, 'all'), default='all')
    parser.add_argument('--first', type=int, default=1)
    parser.add_argument('--last', type=int, default=100000)
    args = parser.parse_args()
    for profile in ROOTS if args.profile == 'all' else (args.profile,):
        run(profile, args.first, args.last)
