"""Rooted degree-ten XII at three attached marks with a double and singleton mate."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import FLOOR, independent_masks, vertices


SIZE = 11
W = (1 << SIZE) - 1
FULL = (1 << 14) - 1
MARKS = FULL ^ W
LEAVES = (11, 12, 13)
MARK_LOWS = (8,) * 3
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
EXPECTED = {
    "no-t2": {"labeled_cuts": 3153, "cut_classes": 34, "completions": 6853,
              "rooted_graphs": 2411, "top": 11},
    "t2": {"labeled_cuts": 150494, "cut_classes": 1848, "completions": 58105,
           "rooted_graphs": 42661, "top": 565, "refined": 40, "local": 42, "joint": 7, "coverage": 0},
}
EXPECTED_AUDIT = {"no-t2": 25, "t2": 440}
EXPECTED_TWELVE = {
    "no-t2": {**EXPECTED["no-t2"], "top": 33},
    "t2": {**EXPECTED["t2"], "top": 697, "refined": 74, "local": 76, "joint": 10},
}


def t3_margins():
    chosen = (4, 4, 2, 2)
    for a, b in ((4, 5), (5, 4), (5, 6)):
        daughters = tuple(2 if i == a else int(i == b) for i in range(SIZE))
        columns = tuple(2 + int(i == 4) - daughters[i] for i in range(4, SIZE))
        yield chosen, columns, daughters, (6, 6, 7, 7), MARKS, 0


def t2_margins():
    selected_marks = (1 << 12) | (1 << 13)
    for attached in (True, False):
        a = 5 if attached else 6
        daughters = tuple(2 if i == a else int(i == 0) for i in range(SIZE))
        exchangeable = tuple(i for i in range(6, SIZE) if i != a)
        for chosen in product(range(3), *(range(4),) * 4):
            if sum(chosen) < 11 or tuple(sorted(chosen[1:])) != chosen[1:]:
                continue
            surplus = sum(chosen) - 11
            for extra in product(range(surplus + 1), repeat=5):
                if sum(extra) != surplus:
                    continue
                if tuple(sorted(extra[i - 6] for i in exchangeable)) != tuple(extra[i - 6] for i in exchangeable):
                    continue
                columns = (3 - daughters[5], *(2 + e - daughters[i] for i, e in enumerate(extra, 6)))
                yield chosen, columns, daughters, (7,) * 5, selected_marks, selected_marks


def completions(cut, width):
    graph = list(cut)
    candidates = tuple((i, j) for i, j in combinations(range(width + 1, SIZE), 2) if not cut[i] & cut[j])

    def visit(start):
        yield tuple(graph)
        for offset in range(start, len(candidates)):
            i, j = candidates[offset]
            if graph[i] & graph[j]:
                continue
            graph[i] |= 1 << j
            graph[j] |= 1 << i
            yield from visit(offset + 1)
            graph[i] ^= 1 << j
            graph[j] ^= 1 << i

    yield from visit(0)


def geometries(profile, counts):
    specs = t2_margins() if profile == "t2" else t3_margins()
    cut_keys, graph_keys = set(), set()
    for chosen, omitted, daughters, fixed, marks, t2_marks in specs:
        width = len(chosen)
        colors = tuple((d, i == width, fixed[i] if i < width else 0) for i, d in enumerate(daughters))
        if sum(chosen) != sum(omitted):
            raise ValueError((chosen, omitted))
        for cut in bipartite_cuts(chosen, omitted):
            counts["labeled_cuts"] += 1
            key = canonical(cut, labels=colors)
            if key in cut_keys:
                continue
            cut_keys.add(key)
            counts["cut_classes"] += 1
            for graph in completions(cut, width):
                counts["completions"] += 1
                key = canonical(graph, labels=colors)
                if key not in graph_keys:
                    graph_keys.add(key)
                    counts["rooted_graphs"] += 1
                    choices = (t2_marks,) if t2_marks else ()
                    yield graph, daughters, fixed, ((1 << width) - 1) | marks, choices


def keep_rank(source, h, c, order, support, root_source, root, t2_choices, independence=13):
    if source == -1:
        return independence == 12 or support & MARKS == MARKS
    if source == root_source:
        return (order, support) == (12, root)
    if source in LEAVES:
        return (order, support.bit_count()) in ((11, 5), (12, 6), (12, 7))
    if (h, c) == (3, 7):
        marks = support & MARKS
        return order == 12 and support.bit_count() == 7 and marks in (MARKS, *t2_choices)
    return True


class Projection(HighProjection):
    def __init__(self, adj, caps, root_source, root, t2_choices, independence=13):
        self.root_source, self.root, self.t2_choices = root_source, root, t2_choices
        super().__init__(adj, independence, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None:
            return rows
        return tuple(row for row in rows if keep_rank(source, self.degrees[source], low, row.n, row.support,
                                                        self.root_source, self.root, self.t2_choices, self.order))


def upper_checks(adjacency, lows, independence=13):
    grade = tuple(row.bit_count() + c for row, c in zip(adjacency, lows, strict=True))
    has_maximum = False
    missing = set(LEAVES)
    floor = FLOOR[independence]
    maximum_cap = 5 * independence + 28 - floor
    for support in independent_masks(adjacency, FULL):
        width = support.bit_count()
        maximum = width <= independence and (independence == 12 or support & MARKS == MARKS)
        leaf_width = width in (5, 6, 7)
        if not leaf_width and not maximum:
            continue
        sources = tuple(i for i in missing if leaf_width and not support & (1 << i)
                        and (width == 6 or not adjacency[i] & ~support))
        if (not maximum or has_maximum) and not sources:
            continue
        chosen = tuple(vertices(support))
        total_grade = sum(grade[i] for i in chosen)
        deficit = sum(8 - lows[i] for i in chosen)
        crossing = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
        shortage = sum(max(0, 2 - q) for q in crossing)
        excess = sum(max(0, q - 2) for q in crossing)
        if (maximum and deficit + shortage <= maximum_cap + width
                and total_grade >= floor - 5 * (independence - width) + excess):
            has_maximum = True
        for i in sources:
            contact = (adjacency[i] & support).bit_count()
            cap, floor = (8, 49) if width == 5 else ((4 + contact, 58) if width == 6 else (6, 63))
            if deficit + shortage - (2 - contact) <= cap and total_grade >= floor + excess:
                missing.remove(i)
        if has_maximum and not missing:
            return True
    return False


def fixed_t_checks(adjacency, lows, forced, t2_choices):
    missing = set(forced)
    ranks = {4: ((MARKS,), 38), 5: (t2_choices, 47)}
    for selected in independent_masks(adjacency, W):
        width = selected.bit_count()
        if width not in ranks:
            continue
        mark_choices, floor = ranks[width]
        chosen = tuple(vertices(selected))
        deficit = sum(8 - lows[i] for i in chosen)
        grade = sum(adjacency[i].bit_count() + lows[i] for i in chosen)
        if deficit > 6 or grade < floor:
            continue
        for marks in mark_choices:
            if any(adjacency[i] & marks for i in chosen):
                continue
            support = selected | marks
            sources = tuple(i for i in missing if not support & (1 << i) and not adjacency[i] & ~support)
            if not sources:
                continue
            crosses = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
            shortage = sum(max(0, 2 - q) for q in crosses)
            excess = sum(max(0, q - 2) for q in crosses) - 1
            if deficit + shortage <= 6 and grade >= floor + excess:
                missing.difference_update(sources)
                if not missing:
                    return True
    return not missing


def test(case, counts, audit=False, independence=13):
    graph, daughters, fixed, root, t2_choices = case
    source = len(fixed)
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    if max(degrees) > 10:
        return
    caps = fixed + (7,) + tuple(min(7, 10 - h) for h in degrees[source + 1:])
    lows = caps + MARK_LOWS
    forced = tuple(i for i, (h, c) in enumerate(zip(degrees[:source], fixed, strict=True)) if (h, c) == (3, 7))
    top_ok = (not forced or fixed_t_checks(adjacency, lows, forced, t2_choices)) and upper_checks(
        adjacency, lows, independence
    )
    if not top_ok and not audit:
        return
    shape = Projection(adjacency, caps, source, root, t2_choices, independence)
    sums = shape.sums(lows)
    reference = shape.possible(shape.global_options, sums) and all(
        shape.possible(shape.patterns(i, 8), sums) for i in LEAVES
    ) and all(shape.possible(shape.patterns(i, 7), sums) for i in forced)
    if reference != top_ok:
        raise ValueError(f"Direct/reference rank mismatch for {case}")
    if audit:
        counts["audited"] += 1
    if reference:
        counts["top"] += 1
        ranges = tuple((c,) if i <= source else tuple(range(max(0, 6 - h), c + 1))
                       for i, (h, c) in enumerate(zip(degrees, caps, strict=True)))
        domains = tight_domains(shape, ranges, MARK_LOWS, LEAVES)
        if domains:
            counts["refined"] += 1
            for label in supported_labels(shape, degrees, domains, LEAVES):
                counts["local"] += 1
                lows = label + MARK_LOWS
                record = graph, daughters, 0, 0, label

                def row_filter(i, row):
                    return keep_rank(i, shape.degrees[i], lows[i], row.order, row.support, source,
                                     root, t2_choices, independence)

                search = dict(independence=independence, row_filter=row_filter, low_good_types=GOOD_TYPES)
                if overlap_search(record, **search)[0]:
                    counts["joint"] += 1
                    covered, required, _ = overlap_search(record, coverage=True, **search)
                    counts["coverage"] += covered
                    if covered:
                        raise ValueError(f"Unexpected joint coverage for {record}, {required} required pairs")
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay(profile, audit, independence=13):
    counts = Counter()
    for case in geometries(profile, counts):
        test(case, counts, audit=audit and counts["rooted_graphs"] % 97 == 1, independence=independence)
        if counts["rooted_graphs"] % 5000 == 0:
            print(profile, dict(counts), flush=True)
    audited = counts.pop("audited", 0)
    expected = EXPECTED_TWELVE if independence == 12 else EXPECTED
    if counts != expected[profile] or audited != (EXPECTED_AUDIT[profile] if audit else 0):
        raise ValueError(f"Unexpected census {profile}: {counts}, audit count {audited}")
    print(profile, dict(counts), flush=True)
    if audit:
        print(f"Direct and inherited source gates agree on {audited} samples", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("t2", "no-t2"), help="run only one root profile")
    parser.add_argument("--independence", type=int, choices=(12, 13), default=13)
    parser.add_argument("--audit", action="store_true", help="also compare upper gates with the generic projection")
    args = parser.parse_args()
    profiles = (args.profile,) if args.profile else ("no-t2", "t2")
    for profile in profiles:
        replay(profile, args.audit, args.independence)
