"""Replay the rooted T2 cuts for three marks with one isolate and distinct mates."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import independent_masks, vertices

SIZE = 11
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
MARKS = FULL ^ W
A, B, J = (11, 12, 13)
SOURCES = (A, B, J)
MARK_LOWS = (8, 8, 8)
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
ROOT_SOURCE = 5
ROOT = 31 | (1 << B) | (1 << J)
FIXED = (7,) * 6
EXPECTED = {
    "attached": {"margin_profiles": 8, "labeled_cuts": 62868, "cut_classes": 316,
                 "completions": 5770, "rooted_graphs": 3484, "top": 7,
                 "refined": 1, "labels": 1},
    "unattached": {"margin_profiles": 12, "labeled_cuts": 76426, "cut_classes": 872,
                   "completions": 27031, "rooted_graphs": 19835, "top": 80,
                   "refined": 10, "labels": 10},
}
EXPECTED_TWELVE = {
    "attached": {**EXPECTED["attached"], "top": 8},
    "unattached": {**EXPECTED["unattached"], "top": 130, "refined": 11, "labels": 11},
}

def margins(attached):
    mate_b = 5 if attached else 6
    for first in (1, 2, 3):
        for rest in combinations_with_replacement((1, 2, 3), 4):
            high_sum = first + sum(rest)
            if high_sum < 13:
                continue
            left = (first - 1, *rest)
            for crossings in combinations_with_replacement(range(2, 6), 5 - int(not attached)):
                q_b = high_sum - 3 - sum(crossings)
                if attached:
                    if q_b:
                        continue
                    right = (2, *crossings)
                else:
                    if not 2 <= q_b <= 6:
                        continue
                    right = (3, q_b - 1, *crossings)
                yield mate_b, left, right


def completions(cut):
    possible = tuple((i, j) for i, j in combinations(range(6, SIZE), 2) if not cut[i] & cut[j])
    graph = list(cut)

    def add(start):
        yield tuple(graph)
        for k in range(start, len(possible)):
            i, j = possible[k]
            if graph[i] & graph[j]:
                continue
            graph[i] |= 1 << j
            graph[j] |= 1 << i
            yield from add(k + 1)
            graph[i] ^= 1 << j
            graph[j] ^= 1 << i

    yield from add(0)


def geometries(attached, counts):
    cut_keys = set()
    graph_keys = set()
    for mate_b, left, right in margins(attached):
        assert sum(left) == sum(right)
        counts["margin_profiles"] += 1
        memberships = tuple(int(i in (0, mate_b)) for i in range(SIZE))
        colors = tuple((i == 0, i == mate_b, i == ROOT_SOURCE, i < 5) for i in range(SIZE))
        for cut in bipartite_cuts(left, right):
            counts["labeled_cuts"] += 1
            key = canonical(cut, labels=colors)
            if key in cut_keys:
                continue
            cut_keys.add(key)
            counts["cut_classes"] += 1
            for graph in completions(cut):
                counts["completions"] += 1
                key = canonical(graph, labels=colors)
                if key not in graph_keys:
                    graph_keys.add(key)
                    counts["rooted_graphs"] += 1
                    yield graph, memberships


def keep_rank(source, h, c, order, support, independence=13):
    if source == -1:
        return independence == 12 or support & MARKS == MARKS
    if source == ROOT_SOURCE:
        return (order, support) == (12, ROOT)
    if source == A:
        return (order, support.bit_count(), support & MARKS) in (
            (11, 5, 0), (11, 5, 1 << B), (12, 7, (1 << B) | (1 << J)),
        )
    if source == B:
        return (order, support.bit_count(), support & MARKS) in (
            (11, 5, 0), (11, 5, 1 << A), (12, 7, (1 << A) | (1 << J)),
        )
    if (h, c) == (3, 7):
        return (order, support.bit_count()) == (12, 7) and (support & MARKS).bit_count() in (2, 3)
    return True


class Projection(HighProjection):
    @cache
    def patterns(self, source, c):
        rows = super().patterns(source, c)
        if source is None:
            return rows
        return tuple(row for row in rows if keep_rank(source, self.degrees[source], c, row.n,
                                                      row.support, self.order))

def top_check(adjacency, caps, forced, independence=13):
    """Find independent upper supports for the maximum, the unrooted leaf and fixed Ts."""
    maximum = independence == 12
    other_leaf = False
    missing = sum(1 << i for i in forced)
    grades = tuple(h.bit_count() + c for h, c in zip(adjacency, caps + MARK_LOWS, strict=True))
    a, b = 1 << A, 1 << B
    isolate = 1 << J
    for chosen in independent_masks(adjacency, W):
        size = chosen.bit_count()
        if size < 4:
            continue
        if size > 5 and maximum:
            continue
        barred = 0
        grade_w = 0
        deficit = 0
        for i in vertices(chosen):
            barred |= adjacency[i]
            grade_w += grades[i]
            deficit += 7 - caps[i]
        if deficit > 2:
            continue
        if not maximum and not barred & MARKS and deficit <= 1 and grade_w - 5 * size >= 19:
            support = chosen | MARKS
            q = tuple((adjacency[i] & support).bit_count() for i in vertices(W ^ chosen))
            shortage = sum(max(0, 2 - d) for d in q)
            excess = sum(max(0, d - 2) for d in q)
            maximum = deficit + shortage <= 1 and grade_w - 5 * size >= 19 + excess
        if size > 5:
            continue
        if missing:
            mark_options = (MARKS,) if size == 4 else (a | isolate, b | isolate)
            for marks in mark_options:
                if barred & marks:
                    continue
                grade = grade_w + 8 + 9 * (marks.bit_count() - 1)
                if grade < 65:
                    continue
                support = chosen | marks
                source_mask = missing & ~support
                candidates = tuple(i for i in vertices(source_mask) if not adjacency[i] & ~support)
                if not candidates:
                    continue
                q = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
                shortage = sum(max(0, 2 - d) for d in q)
                excess = sum(max(0, d - 2) for d in q) - 1
                if size + deficit + shortage <= 6 and grade >= 65 + excess:
                    for i in candidates:
                        missing &= ~(1 << i)
        if not other_leaf and not adjacency[B] & ~chosen:
            leaf_modes = ((a, 49, 8),) if size == 4 else ((0, 49, 8), (a | isolate, 63, 6))
            for marks, grade_floor, cap in leaf_modes:
                if barred & marks:
                    continue
                support = chosen | marks
                grade = grade_w + sum(grades[i] for i in vertices(marks))
                if grade < grade_floor:
                    continue
                q = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ (support | b)))
                shortage = sum(max(0, 2 - d) for d in q)
                excess = sum(max(0, d - 2) for d in q)
                if size + deficit + shortage <= cap and grade >= grade_floor + excess:
                    other_leaf = True
                    break
        if maximum and other_leaf and not missing:
            return True
    return False

def scan(graph, memberships, counts, *, audit=False, independence=13):
    adj = explicit_adjacency(graph, memberships, 0) + (0,)
    degrees = tuple(row.bit_count() for row in adj[:SIZE])
    caps = FIXED + tuple(min(7, 10 - h) for h in degrees[len(FIXED):])
    forced = tuple(i for i in range(len(FIXED)) if degrees[i] == 3)
    top = top_check(adj, caps, forced, independence)
    if not (audit or top):
        return
    shape = Projection(adj, independence, isolate_count=0, upper_lows=caps + MARK_LOWS)
    if audit:
        upper_lows = caps + MARK_LOWS
        sums = shape.sums(upper_lows)
        reference = (independence == 12 or shape.possible(shape.global_options, sums)) and all(
            shape.possible(shape.patterns(i, upper_lows[i]), sums) for i in (*forced, B)
        )
        if not shape.possible(shape.patterns(ROOT_SOURCE, 7), sums) or top != reference:
            raise ValueError(f"Top-row audit disagreed at {graph} with memberships {memberships}")
        counts["audited"] += 1
    if not top:
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()
        return
    counts["top"] += 1
    ranges = tuple((c,) if i < len(FIXED) else tuple(range(max(0, 6 - h), c + 1))
                   for i, (h, c) in enumerate(zip(degrees, caps, strict=True)))
    domains = tight_domains(shape, ranges, MARK_LOWS, SOURCES)
    if domains:
        counts["refined"] += 1
        for label in supported_labels(shape, degrees, domains, SOURCES):
            counts["labels"] += 1
            lows = label + MARK_LOWS

            def row_filter(source, row):
                return keep_rank(source, shape.degrees[source], lows[source], row.order, row.support, independence)

            record = graph, memberships, 0, 1, label
            if overlap_search(record, independence=independence, row_filter=row_filter,
                              low_good_types=GOOD_TYPES)[0]:
                raise ValueError(f"Unexpected joint terminal family at {record}")
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()

def replay(kind, audit, independence=13):
    counts = Counter()
    for index, (graph, memberships) in enumerate(geometries(kind == "attached", counts)):
        scan(graph, memberships, counts, audit=audit and index % 101 == 0, independence=independence)
    audited = counts.pop("audited", 0)
    expected = EXPECTED_TWELVE if independence == 12 else EXPECTED
    if counts != expected[kind]:
        raise ValueError(f"Unexpected {kind} census {counts}")
    if audit and audited != (counts["rooted_graphs"] + 100) // 101:
        raise ValueError(f"Unexpected {kind} audit count {audited}")
    print(f"{kind} T2 root", dict(counts), "zero joint", flush=True)
    if audit:
        print(f"Direct and inherited upper gates agree at {audited} {kind} roots", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kind", choices=tuple(EXPECTED), help="run only one root profile")
    parser.add_argument("--independence", type=int, choices=(12, 13), default=13)
    parser.add_argument("--audit", action="store_true", help="compare upper options with the generic projection")
    args = parser.parse_args()
    for kind in EXPECTED if args.kind is None else (args.kind,):
        replay(kind, args.audit, args.independence)
