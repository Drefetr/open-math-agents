"""Replay the double-mate case for five marks with one bare pair."""

from collections import Counter
from functools import cache
from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


SIZE = 9
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
DAUGHTERS = mask(range(SIZE, SIZE + 3))
MARKS = FULL ^ W
LEAVES = tuple(vertices(MARKS))
PAIR = (12, 13)
MAX_MARKS = DAUGHTERS | (1 << PAIR[0])
MARK_LOWS = (8,) * len(LEAVES)
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
MARK_SELECTIONS = {
    count: tuple(mask(group) for group in combinations(LEAVES, count) if not set(PAIR) <= set(group))
    for count in (1, 3, 4)
}


EXPECTED_GEOMETRY = {"labeled_cuts": 916, "rooted_cuts": 18, "labeled_graphs": 262, "rooted_graphs": 125}
EXPECTED_TOP = {
    "geometries": 125, "grade_ten_possible": 125, "top_maximum": 109,
    "top_leaf": 103, "top_forced_t": 6, "top_family": 4,
}
EXPECTED_FAMILIES = (
    ((32, 48, 448, 448, 194, 259, 28, 28, 44), (7904, 7740)),
    ((32, 80, 416, 448, 386, 69, 42, 28, 28), (8128, 7764)),
    ((32, 96, 400, 448, 68, 387, 26, 44, 44), (8128,)),
    ((48, 80, 416, 448, 387, 69, 42, 28, 28), (8128,)),
)


def bipartite_cuts(left, right):
    """Enumerate cuts with the prescribed degrees on each side."""
    graph = [0] * (len(left) + len(right))

    def visit(i, remaining):
        if i == len(left):
            if not any(remaining):
                yield tuple(graph)
            return
        rows_left = len(left) - i - 1
        mandatory = tuple(j for j, count in enumerate(remaining) if count > rows_left)
        optional = tuple(j for j, count in enumerate(remaining) if 0 < count <= rows_left)
        need = left[i] - len(mandatory)
        if not 0 <= need <= len(optional):
            return
        for extra in combinations(optional, need):
            chosen = (*mandatory, *extra)
            graph[i] = mask(j + len(left) for j in chosen)
            for j in chosen:
                graph[j + len(left)] |= 1 << i
            yield from visit(i + 1, tuple(n - (j in chosen) for j, n in enumerate(remaining)))
            for j in chosen:
                graph[j + len(left)] ^= 1 << i
        graph[i] = 0

    yield from visit(0, right)


def finish_cuts(cut, *, selected=4):
    """Add omitted-omitted bare edges subject to triangle freeness."""
    omitted = tuple(range(selected, len(cut)))
    possible = tuple((i, j) for i, j in combinations(omitted, 2) if not cut[i] & cut[j])
    graph = list(cut)

    def visit(first):
        yield tuple(graph)
        for index in range(first, len(possible)):
            i, j = possible[index]
            if graph[i] & graph[j]:
                continue
            graph[i] |= 1 << j
            graph[j] |= 1 << i
            yield from visit(index + 1)
            graph[i] ^= 1 << j
            graph[j] ^= 1 << i

    yield from visit(0)


def double_geometries(counts):
    root = 15
    cut_keys = set()
    graph_keys = set()
    profiles = ((4, None, (2,) * 5), (1, None, (1, 2, 2, 2, 2)),
                *((1, d, (2,) * 5) for d in (0, 1, 2)))
    for singleton, d_index, omitted_cut in profiles:
        daughters = tuple(2 if i == 0 else int(i == singleton) for i in range(SIZE))
        colors = tuple((d, i < 4) for i, d in enumerate(daughters))
        selected_cut = tuple(3 + int(i == d_index) - daughters[i] for i in range(4))
        for cut in bipartite_cuts(selected_cut, omitted_cut):
            counts["labeled_cuts"] += 1
            key = canonical(cut, labels=colors)
            if key in cut_keys:
                continue
            cut_keys.add(key)
            counts["rooted_cuts"] += 1
            for graph in finish_cuts(cut):
                counts["labeled_graphs"] += 1
                key = canonical(graph, labels=colors)
                if key not in graph_keys:
                    graph_keys.add(key)
                    counts["rooted_graphs"] += 1
                    yield graph, daughters, root


def support_parameters(graph, daughters, caps, degrees):
    adj = explicit_adjacency(graph, daughters, 1)
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    max_rows = []
    terminal_cuts = []
    for outside in independent_masks(graph, W):
        chosen = tuple(vertices(outside))
        width = len(chosen)
        if width < 3:
            continue
        chosen_daughters = 0
        for i in chosen:
            chosen_daughters |= adj[i] & MARKS
        deficit = sum(8 - caps[i] for i in chosen)
        grade = sum(grades[i] for i in chosen)
        if not chosen_daughters and deficit <= width + 1 and grade - 5 * width >= 14:
            maximum = outside | MAX_MARKS
            shortage = sum(max(0, 2 - (adj[i] & maximum).bit_count()) for i in vertices(W ^ outside))
            slack = 1 + width - deficit - shortage
            if slack >= 0:
                max_rows.append((maximum, slack))
        if width not in (3, 4) or deficit > 8:
            continue
        for count in ((4,) if width == 3 else (1, 3)):
            rank_order = 11 if count == 1 else 12
            max_charge = 8 if rank_order == 11 else 6
            marked_grade = grade + 9 * count
            if marked_grade < (49 if rank_order == 11 else 63) or deficit > max_charge:
                continue
            for marks in MARK_SELECTIONS[count]:
                if marks & chosen_daughters:
                    continue
                support = outside | marks
                crossings = tuple((row & support).bit_count() for row in adj)
                omitted = tuple(vertices(FULL ^ support))
                excess = sum(max(0, crossings[i] - 2) for i in omitted)
                shortage = sum(max(0, 2 - crossings[i]) for i in omitted)
                terminal_cuts.append((support, rank_order, marked_grade, deficit + shortage, excess))
    return adj, tuple(max_rows), terminal_cuts


def top_domains(adj, terminal_cuts, forced_t, rooted_xi):
    domains = {}
    for source in (*LEAVES, *forced_t):
        rows = []
        for support, order, grade, charge, excess in terminal_cuts:
            if support & (1 << source) or adj[source] & ~support:
                continue
            if rooted_xi and source == SIZE and (order != 11 or support & W != rooted_xi):
                continue
            if source in forced_t:
                if order != 12 or charge > 6:
                    continue
                allowance = grade - 65 - (excess - 1)
                retained, slots = 5, 2
            else:
                if charge > (9 if order == 11 else 7):
                    continue
                allowance = grade - (49 if order == 11 else 63) - excess
                retained, slots = (6, 2) if order == 11 else (5, 3)
            if allowance >= 0:
                rows.append((support, order, retained, allowance, slots))
        domains[source] = tuple(rows)
    return domains


class PairProjection(HighProjection):
    def __init__(self, adjacency, caps, rooted_xi, maxima):
        self.rooted_xi = rooted_xi
        self.maxima = maxima
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in options if row.support in self.maxima)
        if source is None:
            return options
        if source >= SIZE:
            if self.rooted_xi and source == SIZE:
                return tuple(row for row in options if (row.n, row.support.bit_count(), row.support & W)
                             == (11, 5, self.rooted_xi))
            return tuple(row for row in options if (row.n, row.support.bit_count()) in ((11, 5), (12, 7)))
        if (self.degrees[source], low) == (3, 7):
            return tuple(row for row in options if row.n == 12 and row.support.bit_count() == 7
                         and (row.support & W).bit_count() in (3, 4))
        return options


def top_check(case):
    graph, daughters, rooted_xi = case
    counts = Counter(geometries=1)
    degrees = tuple(row.bit_count() + d for row, d in zip(graph, daughters, strict=True))
    caps = tuple(min(7, 10 - h) for h in degrees)
    if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
        return counts, None
    counts["grade_ten_possible"] += 1
    adj, maxima, cuts = support_parameters(graph, daughters, caps, degrees)
    forced_t = tuple(i for i in vertices(rooted_xi) if degrees[i] == 3)
    if not maxima:
        return counts, None
    domains = top_domains(adj, cuts, forced_t, rooted_xi)
    counts["top_maximum"] += 1
    if any(not domains[i] for i in LEAVES):
        return counts, None
    counts["top_leaf"] += 1
    if not all(domains.values()):
        return counts, None
    counts["top_forced_t"] += 1
    good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True)) if (h + c, c) in GOOD_TYPES)
    max_with_family = []
    for maximum, allowance in maxima:
        restricted = {
            i: tuple(row for row in rows if not maximum & (1 << i)
                     or (maximum & row[0] & good).bit_count() <= allowance + row[4])
            for i, rows in domains.items()
        }
        if has_high_family(restricted, good):
            max_with_family.append(maximum)
    if max_with_family:
        counts["top_family"] += 1
        return counts, (graph, daughters, rooted_xi, tuple(max_with_family))
    return counts, None


def exact_check(case):
    graph, daughters, rooted_xi, maximums = case
    adjacency = explicit_adjacency(graph, daughters, 1)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    shape = PairProjection(adjacency, caps, rooted_xi, frozenset(maximums))
    first_leaves = (SIZE, SIZE + 2, PAIR[0])
    domains = tuple((caps[i],) if rooted_xi & (1 << i) else tuple(range(max(0, 6 - h), caps[i] + 1))
                    for i, h in enumerate(degrees))
    refined = tight_domains(shape, domains, MARK_LOWS, first_leaves)
    if refined:
        raise ValueError(f"Unexpected refined low-spoke domains for {case}: {refined}")
    PairProjection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay():
    geometry = Counter()
    top = Counter()
    surviving = []
    for case in double_geometries(geometry):
        counts, record = top_check(case)
        top.update(counts)
        if record:
            surviving.append(record)
    if geometry != EXPECTED_GEOMETRY or top != EXPECTED_TOP:
        raise ValueError(f"Unexpected upper census: {dict(geometry)}, {dict(top)}")
    daughters = (2, 1) + (0,) * 7
    if any(d != daughters or rooted_xi != 15 for _, d, rooted_xi, _ in surviving):
        raise ValueError(f"Unexpected rooted daughter placement: {surviving}")
    if tuple(sorted((g, maxima) for g, _, _, maxima in surviving)) != EXPECTED_FAMILIES:
        raise ValueError(f"Unexpected optimistic families: {surviving}")
    print(f"Geometry census {dict(geometry)}", flush=True)
    print(f"Optimistic census {dict(top)}", flush=True)
    for case in surviving:
        exact_check(case)
    print(f"Exact refinement rejected all {len(surviving)} joint optimistic geometries.", flush=True)


if __name__ == "__main__":
    replay()
