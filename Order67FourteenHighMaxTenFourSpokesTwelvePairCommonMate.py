"""Daughter-XI-rooted census with four marks, one pair and common mate A."""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from time import perf_counter


from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts
from Order67FourteenHighMaxTenFiveSpokesFiveSingletons import (
    HighProjection,
    has_high_family,
    overlap_search,
    rows_for,
    supported_labels,
    tight_domains,
)
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from Order67TerminalScreen import independent_masks, vertices

W = (1 << 10) - 1
FULL = (1 << 14) - 1
MARKS = FULL ^ W
LEAVES = tuple(range(10, 14))
ROOT = 12
ROOT_SUPPORT = 15 | (1 << 10)
MARK_LOWS = (8,) * 4
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
CUT_PROFILES = (
    ((7, 7, 7, 7), (0, 2, 2, 2, 2, 2)),
    ((7, 7, 7, 7), (1, 1, 2, 2, 2, 2)),
    ((6, 7, 7, 7), (1, 2, 2, 2, 2, 2)),
    ((7, 6, 7, 7), (1, 2, 2, 2, 2, 2)),
    ((5, 7, 7, 7), (2,) * 6),
    ((7, 5, 7, 7), (2,) * 6),
    ((6, 6, 7, 7), (2,) * 6),
    ((7, 6, 6, 7), (2,) * 6),
)


def column_set(lows, right):
    left = tuple(10 - c - 2 * (x == 0) for x, c in enumerate(lows))
    choices = tuple(
        tuple(mask(group) for group in combinations(range(4), degree))
        for degree in right
    )
    cuts = {
        columns
        for columns in product(*choices)
        if tuple(sum(bool(column & (1 << x)) for column in columns) for x in range(4))
        == left
    }
    assert cuts == {cut[4:] for cut in bipartite_cuts(left, right)}
    return cuts


def cut_key(columns, lows):
    symmetries = (
        perm
        for perm in permutations(range(4))
        if perm[0] == 0 and all(lows[x] == lows[perm[x]] for x in range(4))
    )
    return min(
        tuple(sorted(mask(perm[x] for x in vertices(column)) for column in columns))
        for perm in symmetries
    )


def rank(source, h, c, order, support):
    if source in (None, -1):
        return True
    if source == ROOT:
        return order == 11 and support == ROOT_SUPPORT
    if source in LEAVES:
        return (
            (order, support.bit_count(), (support & W).bit_count()) == (11, 5, 4)
            or source < 12
            and (order, support.bit_count(), (support & W).bit_count()) == (12, 7, 4)
        )
    if (h, c) == (3, 7):
        return (
            order == 12 and support.bit_count() == 7 and (support & W).bit_count() == 4
        )
    return True


class Projection(HighProjection):
    def __init__(self, adjacency, caps):
        super().__init__(adjacency, 12, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source in (None, -1):
            return rows
        return tuple(
            row
            for row in rows
            if rank(source, self.degrees[source], low, row.n, row.support)
        )


def expand(graph):
    high = list(graph) + [1 << 11, 1 << 10, 1, 1]
    high[0] |= (1 << 12) | (1 << 13)
    return tuple(high)


def completion(columns):
    left = tuple(
        sum(1 << (4 + j) for j, c in enumerate(columns) if c & (1 << x))
        for x in range(4)
    )
    graph = list(left + columns)
    eligible = tuple(
        (x, y) for x, y in combinations(range(4, 10), 2) if not graph[x] & graph[y]
    )

    def visit(i):
        if i == len(eligible):
            yield tuple(graph)
            return
        x, y = eligible[i]
        yield from visit(i + 1)
        if not graph[x] & graph[y]:
            graph[x] |= 1 << y
            graph[y] |= 1 << x
            yield from visit(i + 1)
            graph[x] ^= 1 << y
            graph[y] ^= 1 << x

    yield from visit(0)


def four_supports(graph, adj):
    supports = []
    choices11 = tuple(1 << i for i in LEAVES)
    choices12 = tuple((1 << i) | (1 << 12) | (1 << 13) for i in (10, 11))
    for chosen in independent_masks(graph, W):
        if chosen.bit_count() != 4:
            continue
        group = tuple(vertices(chosen))
        for n, choices in ((11, choices11), (12, choices12)):
            for m in choices:
                if chosen & 1 and m & ((1 << 12) | (1 << 13)):
                    continue
                support = chosen | m
                crossing = tuple((adj[x] & support).bit_count() for x in range(14))
                omitted = tuple(vertices(FULL ^ support))
                e = sum(max(0, crossing[x] - 2) for x in omitted)
                shortage = sum(max(0, 2 - crossing[x]) for x in omitted)
                supports.append((support, n, group, crossing, e, shortage))
    return tuple(supports)


def direct_rows(supports, adj, degrees, caps):
    tens = tuple(
        x
        for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
        if (h, c) == (3, 7)
    )
    rows = {x: [] for x in LEAVES + tens}
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    for support, n, Wchosen, crossing, e, q in supports:
        grade = sum(grades[x] for x in Wchosen)
        deficit = sum(8 - caps[x] for x in Wchosen)
        for x in rows:
            if support & (1 << x) or adj[x] & ~support:
                continue
            h, c = (1, 8) if x in LEAVES else (degrees[x], caps[x])
            if not rank(x, h, c, n, support):
                continue
            if x not in LEAVES:
                floor, cap, slots = 38, 6, 2
            elif n == 11:
                floor, cap, slots = 40, 8, 2
            else:
                floor, cap, slots = 36, 6, 3
            allowance = grade - floor - e + max(0, crossing[x] - 2)
            if allowance >= 0 and deficit + q - max(0, 2 - crossing[x]) <= cap:
                rows[x].append((support, n, 0, allowance, slots))
    return rows


def upper(graph, adj, degrees, caps, counts, audit):
    shapes = four_supports(graph, adj)
    deleted = []
    while True:
        rows = direct_rows(shapes, adj, degrees, caps)
        if audit:
            generic = Projection(adj, caps)
            lows = caps + MARK_LOWS
            sums = generic.sums(lows)
            for x, options in rows.items():
                assert {(s, n, e, m) for s, n, _, e, m in options} == {
                    (r.support, r.order, r.low_excess, r.slots)
                    for r in rows_for(generic, x, lows, sums)
                }, (graph, caps, x)
            assert len(rows[ROOT]) == 1
            counts["independent centered audit rounds"] += 1
            counts["matched audited centered options"] += sum(map(len, rows.values()))
            Projection.patterns.cache_clear()
            HighProjection.patterns.cache_clear()
        if not all(rows[v] for v in LEAVES):
            counts["missing leaf row"] += 1
            return None
        bad = tuple(v for v in rows if v not in LEAVES and not rows[v])
        if not bad:
            break
        if any(v < 4 for v in bad):
            counts["missing pinned T row"] += 1
            return None
        deleted.append(bad)
        counts["T deletions"] += len(bad)
        caps = tuple(6 if x in bad else c for x, c in enumerate(caps))
    counts["all upper rows"] += 1
    shape = Projection(adj, caps)
    lows = caps + MARK_LOWS
    sums = shape.sums(lows)
    for x, options in rows.items():
        assert {(s, n, e, m) for s, n, _, e, m in options} == {
            (r.support, r.order, r.low_excess, r.slots)
            for r in rows_for(shape, x, lows, sums)
        }, (graph, caps, x)
    counts["matched upper centered rows"] += sum(map(len, rows.values()))
    good = MARKS | mask(
        x
        for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
        if (h + c, c) in GOOD_TYPES
    )
    if not has_high_family(rows, good):
        counts["no upper centered family"] += 1
        return None
    maxima = {r.support: r.low_excess for r in rows_for(shape, -1, lows, sums)}
    independent = {}
    for support in independent_masks(adj, FULL):
        width = support.bit_count()
        if width > 12:
            continue
        grade = sum(shape.degrees[x] + lows[x] for x in vertices(support))
        crossing = tuple(
            (adj[x] & support).bit_count() for x in vertices(FULL ^ support)
        )
        e = sum(max(0, c - 2) for c in crossing)
        q = sum(max(0, 2 - c) for c in crossing)
        delta = sum(8 - lows[x] for x in vertices(support))
        raw = 5 * (12 - width) + grade - e - 84
        assert raw == width + 4 - delta - q
        if raw >= 0:
            independent[support] = raw
    assert maxima == independent
    counts["audited global maxima"] += len(maxima)
    if not maxima:
        counts["missing upper maximum"] += 1
        return None
    selected = rows | {14: tuple((s, 12, 0, e, 0) for s, e in maxima.items())}
    if not has_high_family(selected, good):
        counts["no upper maximum family"] += 1
        return None
    counts["upper maximum family"] += 1
    return shape, caps, deleted, len(maxima)


def exact(graph, adj, degrees, caps, shape, counts):
    domains = tuple(
        (c,) if x < 4 else tuple(range(max(0, 6 - h), c + 1))
        for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
    )
    refined = tight_domains(shape, domains, MARK_LOWS, LEAVES)
    if not refined:
        return []
    counts["refined"] += 1
    labels = []
    # Common projection appends daughters first and pair last: use that order for the generic overlap solver.
    relabel = tuple(range(10)) + (12, 13, 10, 11)

    def reverse_support(s):
        return mask(relabel[x] for x in vertices(s))

    for label in supported_labels(shape, degrees, refined, LEAVES):
        counts["exact labels"] += 1
        lows = label + MARK_LOWS

        def filter_row(source, row):
            return source == -1 or rank(
                relabel[source],
                adj[relabel[source]].bit_count(),
                lows[relabel[source]],
                row.order,
                reverse_support(row.support),
            )

        fixed = (graph, (2,) + (0,) * 9, 1, 0, label)
        accepted, _, details = overlap_search(
            fixed, independence=12, row_filter=filter_row, low_good_types=GOOD_TYPES
        )
        result = {"labels": label, "joint": accepted, "search": details}
        if accepted:
            counts["exact joint"] += 1
            covered, required, detail = overlap_search(
                fixed,
                independence=12,
                coverage=True,
                row_filter=filter_row,
                low_good_types=GOOD_TYPES,
            )
            result.update(
                coverage=covered, required_pairs=required, coverage_stats=detail
            )
            counts["coverage SAT"] += covered
        labels.append(result)
    return labels


def run(output, audit):
    started = perf_counter()
    total = Counter()
    with output.open("w", encoding="utf-8") as out:
        for lows, right in CUT_PROFILES:
            counts = Counter()
            cuts = column_set(lows, right)
            cut_orbits = {cut_key(columns, lows) for columns in cuts}
            counts["labeled cuts"] = len(cuts)
            counts["cut orbits"] = len(cut_orbits)
            colors = tuple((x == 0, lows[x] if x < 4 else 0) for x in range(10))
            seen = set()
            for columns in sorted(cut_orbits):
                for graph in completion(columns):
                    counts["triangle-free completions"] += 1
                    key = canonical(graph, labels=colors)
                    if key in seen:
                        continue
                    seen.add(key)
                    counts["rooted orbits"] += 1
                    adj = expand(graph)
                    degrees = tuple(row.bit_count() for row in adj[:10])
                    assert (
                        tuple(h + c for h, c in zip(degrees[:4], lows, strict=True))
                        == (10,) * 4
                    )
                    caps = lows + tuple(
                        min(
                            6 if graph[0] & (1 << x) and degrees[x] == 3 else 7,
                            10 - degrees[x],
                        )
                        for x in range(4, 10)
                    )
                    top = upper(graph, adj, degrees, caps, counts, audit)
                    if top is not None:
                        shape, clipped, dropped, maxima = top
                        labels = exact(graph, adj, degrees, clipped, shape, counts)
                        print(
                            json.dumps(
                                {
                                    "chosen low spokes": lows,
                                    "W": graph,
                                    "upper labels": clipped,
                                    "T deletions": dropped,
                                    "maxima": maxima,
                                    "labels": labels,
                                }
                            ),
                            file=out,
                            flush=True,
                        )
                        if counts["coverage SAT"]:
                            return False
                    Projection.patterns.cache_clear()
                    HighProjection.patterns.cache_clear()
            report = {
                "chosen low spokes": lows,
                "omitted cut degrees": right,
                "counts": counts,
            }
            print(json.dumps(report), file=out, flush=True)
            print(json.dumps(report), flush=True)
            total.update(counts)
        report = {"counts": total, "seconds": round(perf_counter() - started, 3)}
        print(json.dumps(report), file=out, flush=True)
        print(json.dumps(report), flush=True)
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    raise SystemExit(0 if run(args.output, args.audit) else 1)
