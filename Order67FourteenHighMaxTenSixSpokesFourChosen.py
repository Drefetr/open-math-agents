"""Replay four-mark maxima with six attached leaves at order 67."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFourIsolatesIncidence import Choice, Formula, supported_domains
from Order67FourteenHighMaxTenNineEightSpokes import chunks
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask, triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import compositions
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


SIZE = 8
FULL = (1 << 14) - 1
NONMARKS = (1 << SIZE) - 1
MARKS = FULL ^ NONMARKS
LEAVES = tuple(range(SIZE, 14))
MARK_LOWS = (8,) * 6
LOW_GOOD_NONMARKS = ((9, 7), (10, 6), (10, 7))
MARK_CHOICES = {
    k: tuple(mask(group) for group in combinations(LEAVES, k))
    for k in range(1, 6)
}
EXPECTED_OPTIMISTIC = {
    3: {"maximum": 3868, "leaf": 2142, "max_leaf": 1491, "max_T": 67, "joint": 67},
    4: {"maximum": 81366, "leaf": 15519, "max_leaf": 10758, "max_T": 1875, "joint": 1674},
}
EXPECTED_EXACT = {
    3: {"seed": 27, "root": 27, "refined": 9, "local": 11, "joint": 2, "coverage": 1},
    4: {"seed": 592, "root": 1111, "refined": 19, "local": 35, "joint": 1, "coverage": 1},
}
EXPECTED_JOINT = (
    (
        ((0, 68, 130, 80, 136, 192, 42, 52), (2, 1, 1, 1, 1, 0, 0, 0), 193),
        (7,) * 8, True, 52,
    ),
    (
        ((32, 68, 130, 80, 136, 193, 42, 52), (2, 1, 1, 1, 1, 0, 0, 0), 193),
        (7,) * 8, False, 52,
    ),
    (
        ((0, 0, 128, 128, 96, 144, 144, 108), (2, 2, 1, 1, 0, 0, 0, 0), 108),
        (7, 7, 7, 7, 7, 7, 7, 6), True, 23,
    ),
)
EXPECTED_FORMULAS = {3: (16577, 33452, 75), 4: (103907, 217336, 154)}


@cache
def daughter_distributions(total, size):
    return tuple(ds for ds in compositions(total, size) if max(ds) <= 3)


def maximum_cases(atlas):
    """Enumerate supports and daughter counts satisfying the exact maximum cut."""
    for graph in atlas:
        degrees = tuple(row.bit_count() for row in graph)
        by_daughters = defaultdict(list)
        for selected in independent_masks(graph, NONMARKS):
            width = selected.bit_count()
            if width not in (3, 4):
                continue
            inside = tuple(vertices(selected))
            outside = tuple(vertices(NONMARKS ^ selected))
            if any(degrees[i] > 3 for i in inside):
                continue
            if sum(degrees[i] for i in inside) < 12 - 2 * width:
                continue
            outside_min = tuple(max(0, 2 - (graph[i] & selected).bit_count()) for i in outside)
            if sum(outside_min) > 4:
                continue
            daughters = [0] * SIZE
            for outer in daughter_distributions(4, len(outside)):
                if any(d < lb for d, lb in zip(outer, outside_min, strict=True)):
                    continue
                for i, d in zip(outside, outer, strict=True):
                    daughters[i] = d
                for inner in daughter_distributions(2, width):
                    if any(degrees[i] + d > 3 for i, d in zip(inside, inner, strict=True)):
                        continue
                    for i, d in zip(inside, inner, strict=True):
                        daughters[i] = d
                    by_daughters[tuple(daughters)].append(selected)
        for daughters, roots in by_daughters.items():
            yield graph, daughters, tuple(roots)


def maximum_support(adjacency, selected):
    return selected | mask(i for i in LEAVES if not adjacency[i] & selected)


class OptimisticRows:
    """Leaf and grade-ten seven-spoke rows evaluated at upper low labels."""

    def __init__(self, graph, daughters):
        self.adj = explicit_adjacency(graph, daughters, 0)
        high_degrees = tuple(row.bit_count() for row in self.adj)
        caps = tuple(min(7, 10 - h) for h in high_degrees[:SIZE])
        self.grades = tuple(h + c for h, c in zip(high_degrees, caps + MARK_LOWS, strict=True))
        self.supports = []
        ranks = ((4, 1, 11, 49, 8), (2, 5, 12, 63, 6), (3, 4, 12, 63, 6), (4, 3, 12, 63, 6))
        for nonmarks in independent_masks(graph, NONMARKS):
            chosen = tuple(vertices(nonmarks))
            width = len(chosen)
            if not 2 <= width <= 4:
                continue
            banned = 0
            for i in chosen:
                banned |= self.adj[i] & MARKS
            grade = sum(self.grades[i] for i in chosen)
            deficit = sum(8 - caps[i] for i in chosen)
            for required_width, k, order, floor, cap in ranks:
                if width != required_width or grade + 9 * k < floor or deficit > cap:
                    continue
                for marks in MARK_CHOICES[k]:
                    if marks & banned:
                        continue
                    support = nonmarks | marks
                    crossings = tuple((self.adj[i] & support).bit_count() for i in vertices(FULL ^ support))
                    shortage = sum(max(0, 2 - q) for q in crossings)
                    if deficit + shortage > cap + 1:
                        continue
                    excess = sum(max(0, q - 2) for q in crossings)
                    self.supports.append((support, order, grade + 9 * k, deficit + shortage, excess))

    def rows(self, source, *, grade_ten_seven=False):
        old = self.adj[source]
        for support, order, grades, charge, excess in self.supports:
            if support & (1 << source) or old & ~support:
                continue
            if grade_ten_seven:
                if order != 12 or (support & NONMARKS).bit_count() > 3 or charge > 6:
                    continue
                # The source contributes one unit to the raw high excess.
                allowance = grades - 65 - (excess - 1)
                slots = 2
            else:
                # The retained mate gives the source its one high crossing.
                if charge > (9 if order == 11 else 7):
                    continue
                allowance = grades - (49 if order == 11 else 63) - excess
                slots = order - 9
            if allowance >= 0:
                yield support, order, 5 if order == 12 else 6, allowance, slots


def optimistic_batch(cases):
    counts = {3: Counter(), 4: Counter()}
    survivors = []
    for graph, daughters, roots in cases:
        shape = OptimisticRows(graph, daughters)
        leaf_rows = {i: tuple(shape.rows(i)) for i in LEAVES}
        for selected in roots:
            stats = counts[selected.bit_count()]
            stats["maximum"] += 1
            if not all(leaf_rows.values()) or max(shape.grades) != 10:
                continue
            stats["leaf"] += 1
            maximum = maximum_support(shape.adj, selected)
            good = MARKS | mask(i for i in vertices(selected) if shape.grades[i] >= 9)
            domains = {
                i: rows if not maximum & (1 << i) else
                tuple(row for row in rows if (row[0] & maximum & good).bit_count() <= row[4])
                for i, rows in leaf_rows.items()
            }
            if not all(domains.values()):
                continue
            stats["max_leaf"] += 1
            for i in vertices(selected):
                if shape.grades[i] == 10:
                    domains[i] = tuple(row for row in shape.rows(i, grade_ten_seven=True)
                                       if (row[0] & maximum & good).bit_count() <= 2)
            if not all(domains.values()):
                continue
            stats["max_T"] += 1
            if has_high_family(domains, good):
                stats["joint"] += 1
                survivors.append((graph, daughters, selected))
    return counts, survivors


def leaf_rank(order, width):
    return (order, width) in ((11, 5), (12, 7))


class RootProjection(HighProjection):
    def __init__(self, adjacency, caps, maximum):
        self.maximum = maximum
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, mark, low):
        options = super().patterns(mark, low)
        if mark == -1:
            return tuple(row for row in options if row.support == self.maximum)
        if mark in LEAVES:
            return tuple(row for row in options if leaf_rank(row.n, row.support.bit_count()))
        if mark is not None and (self.degrees[mark], low) == (3, 7):
            return tuple(row for row in options if (row.n, row.support.bit_count()) == (12, 7))
        return options


def exact_labels(graph, daughters, selected, stats):
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    maximum = maximum_support(adjacency, selected)
    projection = RootProjection(adjacency, caps, maximum)
    representatives = tuple(SIZE + sum(daughters[:i]) for i, d in enumerate(daughters) if d)
    anchors = tuple(i for i, (c, h) in enumerate(zip(caps, degrees, strict=True)) if h + c == 10)
    chosen_anchors = tuple(i for i in anchors if selected & (1 << i))
    assignments = set()
    for root in chosen_anchors[:1] or anchors:
        stats["root"] += 1
        domains = tuple(
            (caps[i],) if i == root or selected & (1 << i) else tuple(range(max(0, 6 - h), caps[i] + 1))
            for i, h in enumerate(degrees)
        )
        domains = tight_domains(projection, domains, MARK_LOWS, representatives)
        if domains:
            stats["refined"] += 1
            assignments.update(supported_labels(projection, degrees, domains, representatives))
    RootProjection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    return maximum, degrees, assignments


def exact_case(case):
    graph, daughters, selected = case
    stats = Counter(seed=1)
    maximum, degrees, assignments = exact_labels(graph, daughters, selected, stats)
    stats["local"] += len(assignments)
    joint = []
    for label in sorted(assignments):
        def row_filter(source, row):
            if source == -1:
                return row.support == maximum
            if source in LEAVES:
                return leaf_rank(row.order, row.support.bit_count())
            if (degrees[source], label[source]) == (3, 7):
                return (row.order, row.support.bit_count()) == (12, 7)
            return True

        record = (graph, daughters, 0, 0, label)
        status, _, _ = overlap_search(record, row_filter=row_filter, low_good_types=LOW_GOOD_NONMARKS)
        if status:
            stats["joint"] += 1
            covered, required, _ = overlap_search(record, coverage=True, row_filter=row_filter,
                                                  low_good_types=LOW_GOOD_NONMARKS)
            if covered:
                stats["coverage"] += 1
            joint.append((case, label, covered, required))
    return selected.bit_count(), stats, joint


def incidence(case, label, solver):
    graph, daughters, selected = case
    adjacency = explicit_adjacency(graph, daughters, 0)
    if any((adjacency[i].bit_count() + c, c) not in LOW_GOOD_NONMARKS for i, c in enumerate(label)):
        raise ValueError("An incidence residue has a nonmark without established low-goodness.")
    maximum = maximum_support(adjacency, selected)
    shape = RootProjection(adjacency, label, maximum)
    lows = label + MARK_LOWS
    sums = shape.sums(lows)
    choices = {
        source: tuple(sorted({
            Choice(row.support, row.low_excess, row.slots,
                   row.support & ~adjacency[source] if row.full_growth else 0)
            for row in rows_for(shape, source, lows, sums)
        }))
        for source in (-1, *range(14))
    }
    domains = supported_domains(choices, FULL)
    if not domains:
        raise ValueError("Unexpected empty terminal domains.")
    formula = Formula(adjacency, lows, FULL, domains, isolate_count=0)
    satisfiable = formula.solve(solver)
    sizes = formula.ids.top, len(formula.clauses), len(formula.low_copies)
    width = selected.bit_count()
    if satisfiable or sizes != EXPECTED_FORMULAS[width]:
        raise ValueError((solver, width, sizes, satisfiable))
    print(f"{solver} width {width + 4} UNSAT, variables/clauses/masks {sizes}", flush=True)
    RootProjection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay(workers, solvers):
    atlas = triangle_free_atlas(SIZE)
    if len(atlas) != 410:
        raise ValueError(len(atlas))
    optimistic = {3: Counter(), 4: Counter()}
    exact = {3: Counter(), 4: Counter()}
    representatives = {}
    joint = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for counts, cases in pool.map(optimistic_batch, chunks(maximum_cases(atlas), 96)):
            for width in counts:
                optimistic[width].update(counts[width])
            for graph, daughters, selected in cases:
                colors = tuple((d, bool(selected & (1 << i))) for i, d in enumerate(daughters))
                key = canonical(graph, labels=colors)
                representatives.setdefault(key, (graph, daughters, selected))
        if optimistic != EXPECTED_OPTIMISTIC:
            raise ValueError(optimistic)
        print("Optimistic rooted census", optimistic, flush=True)
        cases = sorted(representatives.values(), key=lambda case: case[2].bit_count())
        for width, stats, records in pool.map(exact_case, cases, chunksize=4):
            exact[width].update(stats)
            joint.extend(records)
    if exact != EXPECTED_EXACT or sorted(joint) != sorted(EXPECTED_JOINT):
        raise ValueError((exact, joint))
    print("Exact rooted census", exact, flush=True)
    for solver in solvers:
        for case, label, covered, _ in joint:
            if covered:
                incidence(case, label, solver)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--solver", action="append", choices=("cadical195", "glucose42"))
    args = parser.parse_args()
    replay(args.workers, args.solver or ("cadical195", "glucose42"))
