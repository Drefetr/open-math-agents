"""Replay widths eight and nine for maxima using six attached marks at order 67."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFourIsolatesIncidence import Choice, Formula, supported_domains
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection, Option
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import geometries
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask, triangle_free_atlas
from Order67TerminalScreen import FLOOR, independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


SIZE = 8
FULL = (1 << 14) - 1
NONMARKS = (1 << SIZE) - 1
MARKS = FULL ^ NONMARKS
LEAVES = tuple(range(SIZE, 14))
MARK_LOWS = (8,) * 6
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
EXPECTED_OPTIMISTIC = {
    8: {
        "unattached_root": 451574, "maximum_cut": 339891, "leaf": 40756,
        "selected_T": 37470, "max_leaf": 13083, "witness_load": 6233, "joint": 5127,
    },
    9: {
        "unattached_root": 145684, "maximum_cut": 145344, "leaf": 4853,
        "selected_T": 4842, "max_leaf": 4685, "witness_load": 3625, "joint": 2402,
    },
}
EXPECTED_ROOTS = {8: 2473, 9: 1446}
EXPECTED_EXACT = {
    8: {"seed": 2473, "local": 462, "joint": 11, "coverage": 5, "exact_witness": 2},
    9: {"seed": 1446, "local": 255},
}
FIRST = ((0, 0, 128, 128, 96, 144, 144, 108), (2, 2, 1, 1, 0, 0, 0, 0))
SECOND = ((0, 68, 130, 80, 136, 192, 42, 52), (2, 1, 1, 1, 1, 0, 0, 0))
EXPECTED_COVERAGE = {
    8: (
        ((*FIRST, 96), (7, 7, 7, 7, 7, 7, 7, 6), 23, True),
        ((*FIRST, 144), (7, 7, 7, 7, 7, 7, 7, 6), 23, True),
        *(((*SECOND, 192), (c,) + (7,) * 7, required, False)
          for c, required in ((5, 44), (6, 44), (7, 52))),
    ),
    9: (),
}
EXPECTED_FORMULAS = {96: (134719, 285049, 257), 144: (184646, 395923, 309)}


def high_cut(graph, daughters, selected):
    """Return the high-only shortage at a maximum choosing all marks."""
    return sum(max(0, 2 - daughters[i] - (graph[i] & selected).bit_count())
               for i in vertices(NONMARKS ^ selected))


def excess_budget(graph, daughters, selected, caps):
    w = selected.bit_count()
    h = sum(graph[i].bit_count() for i in vertices(selected))
    deficit = sum(7 - caps[i] for i in vertices(selected))
    shortage = high_cut(graph, daughters, selected)
    if h + 2 * w - deficit < 6:
        return -1
    # Subtract the omitted-high excess H + 2*w - 10 + shortage from the raw surplus.
    return 4 - deficit - shortage


def daughter_masks(daughters):
    result = []
    first = SIZE
    for count in daughters:
        result.append(((1 << count) - 1) << first)
        first += count
    return tuple(result)


def leaf_domains(graph, degrees, caps, girls, supports):
    top = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    rows = {i: [] for i in LEAVES}
    for support, chosen, outside in supports:
        w = len(chosen)
        sources = 0
        for i in chosen:
            sources |= girls[i]
        retained_daughters = sources.bit_count()
        if not 1 <= retained_daughters <= w - 1 or (w == 4 and retained_daughters != 3):
            continue
        grade = sum(top[i] for i in chosen)
        charge = sum(8 - caps[i] for i in chosen) + 2 * w - 3 - retained_daughters
        if grade < 9 * w or charge > 6:
            continue
        available = MARKS ^ sources
        removals = (
            (1 << i for i in vertices(available)) if retained_daughters < w - 1 else (0,)
        )
        for removed in removals:
            chosen_marks = available ^ removed
            crossings = tuple((graph[i] & support).bit_count() + (girls[i] & chosen_marks).bit_count()
                              for i in outside)
            if charge + sum(max(0, 2 - q) for q in crossings) > 6:
                continue
            allowance = grade - 9 * w - sum(max(0, q - 2) for q in crossings)
            if allowance < 0:
                continue
            row = (support | chosen_marks, 12, 5, allowance, 3)
            for i in vertices(sources):
                rows[i].append(row)
    return rows


def unattached_t_rows(graph, degrees, caps, girls, source):
    """An unattached T retains its three old W neighbors in the full XII."""
    support = graph[source]
    chosen = tuple(vertices(support))
    barred = 0
    for i in chosen:
        barred |= girls[i]
    d = barred.bit_count()
    charge = sum(8 - caps[i] for i in chosen) + 4 - d
    grade = sum(degrees[i] + caps[i] for i in chosen)
    if not 1 <= d <= 2 or charge > 6 or grade < 29:
        return
    available = MARKS ^ barred
    outside = tuple(vertices(NONMARKS ^ (support | (1 << source))))
    removals = ((1 << i for i in vertices(available)) if d == 1 else (0,))
    for removed in removals:
        chosen_marks = available ^ removed
        crossings = tuple((graph[i] & support).bit_count() + (girls[i] & chosen_marks).bit_count()
                          for i in outside)
        if charge + sum(max(0, 2 - q) for q in crossings) > 6:
            continue
        allowance = grade - 29 - sum(max(0, q - 2) for q in crossings)
        if allowance >= 0:
            yield support | chosen_marks, 12, 5, allowance, 2


def allocations(top, degrees, selected):
    possible_t = tuple(i for i in vertices(selected) if degrees[i] == 3)
    for keep in range(len(possible_t) + 1):
        for chosen_t in combinations(possible_t, keep):
            caps = tuple(6 if i in possible_t and i not in chosen_t else c for i, c in enumerate(top))
            yield caps, chosen_t


def typed_feasible(graph, daughters, degrees, caps, girls, supports, selected, selected_t, row_cache):
    allowance = excess_budget(graph, daughters, selected, caps)
    if 2 * len(selected_t) > allowance:
        return False
    if caps not in row_cache:
        row_cache[caps] = leaf_domains(graph, degrees, caps, girls, supports), {}
    leaves, t_rows = row_cache[caps]
    maximum = selected | MARKS
    good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                        if (h + c, c) in GOOD_TYPES)
    domains = {
        i: tuple(row for row in rows if (row[0] & maximum & good).bit_count() <= 3 + allowance)
        for i, rows in leaves.items()
    }
    if not all(domains.values()):
        return False
    # Each selected T charges two units. Each other unit witnesses at most three leaf demands.
    need = sum(min((row[0] & MARKS).bit_count() - 3 for row in rows) for rows in domains.values())
    if need > 3 * (allowance - 2 * len(selected_t)):
        return False
    for i in selected_t:
        if i not in t_rows:
            t_rows[i] = tuple(unattached_t_rows(graph, degrees, caps, girls, i))
        domains[i] = tuple(row for row in t_rows[i] if (row[0] & maximum & good).bit_count() <= 2 + allowance)
    return all(domains.values()) and has_high_family(domains, good)


def optimistic_graph(task):
    graph, nonmark_width = task
    stats = Counter()
    seeds = []
    supports = []
    for support in independent_masks(graph, NONMARKS):
        if 2 <= support.bit_count() <= 4:
            supports.append((support, tuple(vertices(support)), tuple(vertices(NONMARKS ^ support))))
    for _, daughters, _, degrees in geometries((graph,), 0, isolate_count=0):
        if any(d == 3 and h > 3 for d, h in zip(daughters, degrees, strict=True)):
            continue
        caps = tuple(min(7, 10 - h) for h in degrees)
        if max(h + c for h, c in zip(degrees, caps, strict=True)) < 10:
            continue
        parents = mask(i for i, d in enumerate(daughters) if d)
        roots = []
        for support, chosen, _ in supports:
            if len(chosen) != nonmark_width or support & parents:
                continue
            stats["unattached_root"] += 1
            allowance = excess_budget(graph, daughters, support, caps)
            if allowance >= 0:
                stats["maximum_cut"] += 1
                roots.append((support, allowance))
        if not roots:
            continue
        girls = daughter_masks(daughters)
        leaves = leaf_domains(graph, degrees, caps, girls, supports)
        if not all(leaves.values()):
            continue
        # Dropping a chosen upper label can remove at most one low-good vertex
        # per lost unit, while costing the same unit of the receiver allowance.
        good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                            if (h + c, c) in GOOD_TYPES)
        type_rows = {}
        for selected, allowance in roots:
            stats["leaf"] += 1
            maximum = selected | MARKS
            forced_drops = 0
            for source in vertices(selected):
                if degrees[source] != 3:
                    continue
                if not any((row[0] & maximum & good).bit_count() <= 2 + allowance
                           for row in unattached_t_rows(graph, degrees, caps, girls, source)):
                    forced_drops += 1
            if forced_drops > allowance:
                continue
            stats["selected_T"] += 1
            domains = {
                i: tuple(row for row in rows if (row[0] & maximum & good).bit_count() <= 3 + allowance)
                for i, rows in leaves.items()
            }
            if not all(domains.values()):
                continue
            stats["max_leaf"] += 1
            needed = sum(min((row[0] & MARKS).bit_count() - 3 for row in rows)
                         for rows in domains.values())
            if needed > 3 * (allowance - forced_drops):
                continue
            stats["witness_load"] += 1
            if has_high_family(domains, good):
                stats["joint"] += 1
                if any(typed_feasible(graph, daughters, degrees, chosen_caps, girls, supports,
                                      selected, selected_t, type_rows)
                       for chosen_caps, selected_t in allocations(caps, degrees, selected)):
                    seeds.append((graph, daughters, selected))
    return stats, seeds


BASIS = {n: grade - 5 * n for n, grade in FLOOR.items()}


class RootProjection(HighProjection):
    """No-isolate rank rows with source-label bounds compiled per support."""

    def __init__(self, adjacency, caps, maxima):
        self.maxima = frozenset(maxima)
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    def maximum_rows(self):
        options = []
        for support, count, base, excess, shortage, _, top in self.contexts:
            if support not in self.maxima:
                continue
            raw = BASIS[13] + excess - base
            required = max(raw, BASIS[13] - 28 + 7 * count + shortage)
            if required <= top:
                options.append(Option(support, 13, 0, 0, raw, required))
        return tuple(options)

    @cache
    def patterns(self, source, low):
        if source is None:
            return ()
        if source == -1:
            return self.maximum_rows()
        return self.compiled_source(source).get(low, ())

    @cache
    def compiled_source(self, source):
        degree = self.degrees[source]
        ceiling = self.caps[source]
        minimum = 8 if source >= 8 else max(0, 6 - degree)
        options = {low: [] for low in range(minimum, ceiling + 1)}
        source_bit = 1 << source
        for support, count, base, excess, shortage, crosses, top in self.contexts:
            if support & source_bit or (source >= 8 and count != 7):
                continue
            kept = crosses[source]
            lost = degree - kept
            other_excess = excess - max(0, kept - 2)
            other_shortage = shortage - max(0, 2 - kept)
            first_order = 12 if source >= 8 else max(9, count, degree + minimum + lost)
            final_order = 12 if source >= 8 else 13
            for order in range(first_order, final_order + 1):
                raw_base = BASIS[order] + other_excess - base
                cap_base = BASIS[order] - 28 + 7 * count + other_shortage
                raw_room = top - raw_base
                # For retained old lows r, raw and cap bound r by these two values.
                retained_room = min(raw_room + 2 - kept, top - cap_base)
                if raw_room < 0 or retained_room < 0:
                    continue
                limit = min(
                    ceiling,
                    order - degree - lost,
                    (2 * order - degree - lost - count) // 2,
                    (retained_room + order - degree - lost) // 2,
                )
                if degree == 3 and (order, count) != (12, 7):
                    limit = min(limit, 6)
                for low in range(minimum, limit + 1):
                    retained = max(0, 2 * low + degree + lost - order)
                    raw = raw_base + max(0, kept + retained - 2)
                    required = max(raw, cap_base + retained)
                    options[low].append(Option(support, order, 0, retained, raw, required))
        return {low: tuple(rows) for low, rows in options.items()}


def label_choices(shape, degrees, caps, daughters):
    first_leaves = tuple(SIZE + sum(daughters[:i]) for i, d in enumerate(daughters) if d)
    domains = tuple(tuple(range(max(0, 6 - h), c + 1)) for h, c in zip(degrees, caps, strict=True))
    domains = tight_domains(shape, domains, MARK_LOWS, first_leaves)
    if domains and any(h + max(domain) == 10 for h, domain in zip(degrees, domains, strict=True)):
        yield from (lows for lows in supported_labels(shape, degrees, domains, first_leaves)
                    if any(h + c == 10 for h, c in zip(degrees, lows, strict=True)))


def classify_labels(graph, daughters, degrees, roots, labels):
    stats = Counter()
    joint = []
    girls = daughter_masks(daughters)
    supports = tuple((r, tuple(vertices(r)), tuple(vertices(NONMARKS ^ r)))
                     for r in independent_masks(graph, NONMARKS) if 2 <= r.bit_count() <= 4)
    row_cache = {}
    for selected in roots:
        stats["seed"] += 1
        maximum = selected | MARKS
        for label in labels:
            if excess_budget(graph, daughters, selected, label) < 0:
                continue
            stats["local"] += 1

            def row_filter(source, row):
                if source == -1:
                    return row.support == maximum
                if source >= SIZE or (degrees[source], label[source]) == (3, 7):
                    return (row.order, row.support.bit_count()) == (12, 7)
                return True

            record = (graph, daughters, 0, 0, label)
            status, _, _ = overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)
            if status:
                stats["joint"] += 1
                covered, required, _ = overlap_search(record, coverage=True, row_filter=row_filter,
                                                      low_good_types=GOOD_TYPES)
                if covered:
                    stats["coverage"] += 1
                if covered:
                    selected_t = tuple(i for i in vertices(selected) if (degrees[i], label[i]) == (3, 7))
                    witness = typed_feasible(graph, daughters, degrees, label, girls, supports,
                                             selected, selected_t, row_cache)
                    if witness:
                        stats["exact_witness"] += 1
                else:
                    witness = False
                joint.append(((graph, daughters, selected), label, covered, required, witness))
    return stats, joint


def exact_group(task):
    (graph, daughters), roots = task
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    projection = RootProjection(adjacency, caps, (r | MARKS for r in roots))
    labels = tuple(label_choices(projection, degrees, caps, daughters))
    RootProjection.patterns.cache_clear()
    RootProjection.compiled_source.cache_clear()
    return classify_labels(graph, daughters, degrees, roots, labels)


def incidence(case, label, solver):
    graph, daughters, selected = case
    adjacency = explicit_adjacency(graph, daughters, 0)
    if any((adjacency[i].bit_count() + c, c) not in GOOD_TYPES for i, c in enumerate(label)):
        raise ValueError("An incidence residue has an uncertified high")
    shape = RootProjection(adjacency, label, (selected | MARKS,))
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
        raise ValueError("Unexpected empty incidence domains")
    formula = Formula(adjacency, lows, FULL, domains, isolate_count=0)
    satisfiable = formula.solve(solver)
    RootProjection.patterns.cache_clear()
    RootProjection.compiled_source.cache_clear()
    return satisfiable, formula.ids.top, len(formula.clauses), len(formula.low_copies)


def replay(width, workers, solvers):
    atlas = triangle_free_atlas(SIZE)
    if len(atlas) != 410:
        raise ValueError(f"Unexpected atlas size {len(atlas)}")
    optimistic = Counter()
    exact = Counter()
    representatives = {}
    joint = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        tasks = ((graph, width - 6) for graph in atlas)
        for index, (counts, cases) in enumerate(pool.map(optimistic_graph, tasks), 1):
            optimistic.update(counts)
            for graph, daughters, selected in cases:
                colors = tuple((d, bool(selected & (1 << i))) for i, d in enumerate(daughters))
                representatives.setdefault(canonical(graph, labels=colors), (graph, daughters, selected))
            if index % 100 == 0:
                print(f"Scanned {index} of 410 atlas graphs", flush=True)
        if optimistic != EXPECTED_OPTIMISTIC[width] or len(representatives) != EXPECTED_ROOTS[width]:
            raise ValueError(f"Unexpected optimistic census: {dict(optimistic)}, {len(representatives)} roots")
        print(f"Optimistic width {width}: {dict(optimistic)}, {len(representatives)} rooted geometries", flush=True)
        groups = defaultdict(list)
        for graph, daughters, selected in representatives.values():
            groups[graph, daughters].append(selected)
        for index, (counts, rows) in enumerate(pool.map(exact_group, groups.items(), chunksize=4), 1):
            exact.update(counts)
            joint.extend(rows)
            if index % 500 == 0:
                print(f"Scanned {index} of {len(groups)} grouped exact checks", flush=True)
    coverage = tuple(sorted((case, label, required, witness)
                            for case, label, covered, required, witness in joint if covered))
    if exact != EXPECTED_EXACT[width] or coverage != EXPECTED_COVERAGE[width]:
        raise ValueError(f"Unexpected exact census: {dict(exact)}, coverage {coverage}")
    print(f"Exact width {width}: {dict(exact)}, {exact['joint']} joint", flush=True)
    for case, label, _, witness in coverage:
        if not witness:
            print(f"Combined witness bound excludes {case}, label {label}", flush=True)
            continue
        for solver in solvers:
            sat, *sizes = incidence(case, label, solver)
            if sat or tuple(sizes) != EXPECTED_FORMULAS[case[2]]:
                raise ValueError((solver, case, label, sat, sizes))
            print(f"{solver} width {width} UNSAT, nonmark mask {case[2]}, "
                  f"variables/clauses/masks {tuple(sizes)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, choices=(8, 9), help="Check one width; the default checks both.")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--solver", choices=("cadical195", "glucose42"))
    args = parser.parse_args()
    solvers = (args.solver,) if args.solver else ("cadical195", "glucose42")
    for width in (args.width,) if args.width else (8, 9):
        replay(width, args.workers, solvers)
