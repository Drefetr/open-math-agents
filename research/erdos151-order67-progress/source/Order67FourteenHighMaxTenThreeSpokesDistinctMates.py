"""Rooted terminal replays with three daughters at distinct mates."""

import argparse
from collections import Counter
from functools import cache
from itertools import product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts, finish_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighMaxTenThreeSpokesAttachedDoubleMate import (
    GOOD_TYPES, LEAVES, MARK_LOWS, MARKS, SIZE, completions, test, upper_checks,
)
from Order67FourteenHighSixXSevenUsedGradeTen import canonical


TWO_MARK_CHOICES = tuple(MARKS ^ (1 << i) for i in range(SIZE, 14))
ROOT_TWO_MARKS = MARKS ^ (1 << SIZE)
EXPECTED = {
    "no-t": {"labeled_cuts": 28620, "cut_classes": 210, "completions": 84320,
             "rooted_graphs": 43957, "top": 2, "refined": 2, "local": 9},
    "no-t2": {"labeled_cuts": 2914, "cut_classes": 51, "completions": 10540,
              "rooted_graphs": 3748, "top": 10},
    "t2": {"labeled_cuts": 288523, "cut_classes": 6748, "completions": 207854,
           "rooted_graphs": 165463, "top": 495, "refined": 30, "local": 30},
}
EXPECTED_AUDIT = {"no-t": 0, "no-t2": 39, "t2": 1706}
EXPECTED_TWELVE = {
    "no-t": {**EXPECTED["no-t"], "top": 51, "refined": 4},
    "no-t2": {**EXPECTED["no-t2"], "top": 95},
    "t2": {**EXPECTED["t2"], "top": 846},
}


def t3_margins():
    for mates in ((4, 5, 6), (5, 6, 7)):
        daughters = tuple(int(i in mates) for i in range(SIZE))
        omitted = tuple(2 + int(i == 4) - daughters[i] for i in range(4, SIZE))
        yield (4, 4, 2, 2), omitted, daughters, (6, 6, 7, 7), MARKS, ()


def t2_margins():
    for mates in ((0, 5, 6), (0, 6, 7)):
        daughters = tuple(int(i in mates) for i in range(SIZE))
        unattached = tuple(i for i in range(6, SIZE) if i not in mates)
        for chosen in product(range(3), *(range(4),) * 4):
            cut_sum = sum(chosen)
            if cut_sum < 11 or tuple(sorted(chosen[1:])) != chosen[1:]:
                continue
            excess = cut_sum - 11
            for extra in product(range(excess + 1), repeat=5):
                if sum(extra) != excess:
                    continue
                values = tuple(extra[i - 6] for i in unattached)
                if tuple(sorted(values)) != values:
                    continue
                if 5 not in mates and extra[0] > extra[1]:
                    continue
                omitted = (3 - daughters[5], *(2 + e - daughters[i] for i, e in enumerate(extra, 6)))
                yield chosen, omitted, daughters, (7,) * 5, ROOT_TWO_MARKS, TWO_MARK_CHOICES


def geometries(profile, counts):
    margins = t2_margins() if profile == "t2" else t3_margins()
    cut_keys, graph_keys = set(), set()
    for chosen, omitted, daughters, fixed, marks, choices in margins:
        width = len(chosen)
        colors = tuple((d, i == width, fixed[i] if i < width else 0) for i, d in enumerate(daughters))
        if sum(chosen) != sum(omitted):
            raise ValueError(f"Inconsistent cut margins {chosen}, {omitted}")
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
                    yield graph, daughters, fixed, ((1 << width) - 1) | marks, choices


NO_T_DAUGHTERS = (1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0)
NO_T_ROOT = 31 | (MARKS ^ (1 << SIZE))
R, D, P, E = (2, 7), (4, 6), (3, 6), (1, 7)
NO_T_TYPES = (
    ((R, R, R, R, R), -1),
    ((D, R, R, R, R), 1),
    ((P, R, R, R, R), 0),
    ((D, R, R, R, E), 0),
)


def no_t_geometries(counts):
    cut_keys, graph_keys = set(), set()
    for types, special in NO_T_TYPES:
        for mate in sorted(set(types)):
            others = list(types)
            others.remove(mate)
            chosen = (mate, *sorted(others))
            fixed = tuple(c for _, c in chosen)
            rows = tuple(h - NO_T_DAUGHTERS[i] for i, (h, _) in enumerate(chosen))
            colors = tuple((d, fixed[i] if i < 5 else 0) for i, d in enumerate(NO_T_DAUGHTERS))
            for site in (5, 7) if special else (None,):
                columns = tuple(2 + special * (i == site) - NO_T_DAUGHTERS[i] for i in range(5, SIZE))
                if sum(rows) != sum(columns):
                    raise ValueError(f"Inconsistent cut margins {rows}, {columns}")
                for cut in bipartite_cuts(rows, columns):
                    counts["labeled_cuts"] += 1
                    key = canonical(cut, labels=colors)
                    if key in cut_keys:
                        continue
                    cut_keys.add(key)
                    counts["cut_classes"] += 1
                    for graph in finish_cuts(cut, selected=5):
                        counts["completions"] += 1
                        key = canonical(graph, labels=colors)
                        if key not in graph_keys:
                            graph_keys.add(key)
                            counts["rooted_graphs"] += 1
                            yield graph, fixed


def no_t_rank(source, order, support, independence=13):
    if source == -1:
        return independence == 12 or support & MARKS == MARKS
    if source == SIZE:
        return (order, support) == (12, NO_T_ROOT)
    if source in LEAVES:
        return order == 12 and support.bit_count() == 7
    return True


class NoTProjection(HighProjection):
    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None:
            return rows
        return tuple(row for row in rows if no_t_rank(source, row.n, row.support, self.order))


def no_t_test(graph, fixed, counts, independence=13):
    adjacency = explicit_adjacency(graph, NO_T_DAUGHTERS, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    if max(degrees) > 10:
        return
    caps = fixed + tuple(min(6 if h == 3 else 7, 10 - h) for h in degrees[len(fixed):])
    lows = caps + MARK_LOWS
    if (max(h + c for h, c in zip(degrees, caps, strict=True)) < 10
            or not upper_checks(adjacency, lows, independence)):
        return
    shape = NoTProjection(adjacency, independence, isolate_count=0, upper_lows=lows)
    sums = shape.sums(lows)
    if shape.possible(shape.global_options, sums) and all(shape.possible(shape.patterns(i, 8), sums) for i in LEAVES):
        counts["top"] += 1
        ranges = tuple((c,) if i < len(fixed) else tuple(range(max(0, 6 - h), c + 1))
                       for i, (h, c) in enumerate(zip(degrees, caps, strict=True)))
        domains = tight_domains(shape, ranges, MARK_LOWS, LEAVES)
        if domains:
            counts["refined"] += 1
            for label in supported_labels(shape, degrees, domains, LEAVES):
                if max(h + c for h, c in zip(degrees, label, strict=True)) < 10:
                    continue
                counts["local"] += 1
                record = graph, NO_T_DAUGHTERS, 0, 0, label

                def row_filter(source, row):
                    return no_t_rank(source, row.order, row.support, independence)

                search = dict(independence=independence, row_filter=row_filter, low_good_types=GOOD_TYPES)
                if overlap_search(record, **search)[0]:
                    counts["joint"] += 1
                    covered, required, _ = overlap_search(record, coverage=True, **search)
                    counts["coverage"] += covered
                    if covered:
                        raise ValueError(f"Unexpected joint coverage for {record}, {required} required pairs")
    NoTProjection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay(profile, audit, independence=13):
    counts = Counter()
    if profile == "no-t":
        for graph, fixed in no_t_geometries(counts):
            no_t_test(graph, fixed, counts, independence=independence)
    else:
        for case in geometries(profile, counts):
            test(case, counts, audit=audit and counts["rooted_graphs"] % 97 == 1, independence=independence)
            if counts["rooted_graphs"] % 10000 == 0:
                print(profile, counts["rooted_graphs"], "rooted graphs", flush=True)
    audited = counts.pop("audited", 0)
    expected = EXPECTED_TWELVE if independence == 12 else EXPECTED
    if counts != expected[profile] or audited != (EXPECTED_AUDIT[profile] if audit else 0):
        raise ValueError(f"Unexpected {profile} census {counts}, audit count {audited}")
    print(profile, dict(counts), flush=True)
    if audited:
        print(f"Direct and inherited source gates agree on {audited} samples", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("no-t", "no-t2", "t2"), help="run only one root profile")
    parser.add_argument("--independence", type=int, choices=(12, 13), default=13)
    parser.add_argument("--audit", action="store_true", help="also compare the T rank gates with the generic projection")
    args = parser.parse_args()
    profiles = (args.profile,) if args.profile else ("no-t", "no-t2", "t2")
    for profile in profiles:
        replay(profile, args.audit, args.independence)
