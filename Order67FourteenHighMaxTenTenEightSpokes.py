"""High projection and directed overlap for ten eight-spoke highs."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import sys
from typing import NamedTuple

for directory in Path(__file__).resolve().parents:
    if (directory / "Order67FourteenHighMaxTenSixIsolates.py").is_file():
        sys.path.insert(0, str(directory))
        break

from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenElevenEightSpokes import (
    allowed_geometries,
    explicit_adjacency,
    possible_append,
    screen_geometry,
)
from Order67TerminalScreen import independent_masks, vertices



EIGHT_SPOKE_COUNT = 10
EXPECTED_COUNTS = {
    "shapes": 3707,
    "maximum": 3691,
    "isolates": 3691,
    "leaves": 169,
    "grade_ten_roots": 484,
    "refined": 109,
    "labels": 9243,
    "local": 218,
}
EXPECTED_TWELVE = {
    "shapes": 3707,
    "maximum": 3707,
    "isolates": 3707,
    "leaves": 94,
    "grade_ten_roots": 259,
    "refined": 5,
    "labels": 352,
    "local": 5,
}
EXPECTED_OVERLAP = (
    ((0, 0, 0, 0), (2, 2, 3, 3), 0, 0, (7, 7, 7, 7)),
    ((0, 0, 8, 4), (3, 3, 1, 1), 1, 0, (7, 7, 7, 7)),
)


class Row(NamedTuple):
    support: int
    order: int
    low_excess: int
    slots: int
    full_growth: bool


def rows_for(shape, mark, lows, sums):
    result = set()
    if mark == -1:
        for row in shape.available(shape.patterns(-1, 0), sums):
            result.add(Row(row.support, row.n, sums[row.support] - row.raw_floor, 0, False))
        return tuple(sorted(result))
    degree = shape.degrees[mark]
    grade = lows[mark] + degree
    for row in shape.available(shape.patterns(mark, lows[mark]), sums):
        moves = row.n - grade
        t = row.support.bit_count()
        lost_lows = max(0, lows[mark] - (row.n - t))
        slots = 2 * moves - lost_lows
        result.add(Row(row.support, row.n, sums[row.support] - row.raw_floor,
                       slots, t == degree + 2 * moves))
    return tuple(sorted(result))


def coverage_masks(shape, lows, grades, low_good, options):
    adj = shape.adj
    high_good = sum(
        1 << i for i in range(14)
        if grades[i] >= 7 and not possible_append(shape, i, lows, high=True)
    )
    masks = tuple(
        m for m in independent_masks(adj, (1 << len(adj)) - 1)
        if 2 <= m.bit_count() <= 5
    )
    required = []
    for a, b in combinations(range(14), 2):
        if adj[a] & (1 << b) or adj[a] & adj[b]:
            continue
        if any(
            high_good & (1 << x) and low_good & (1 << y)
            and (high_good & (1 << y) or not (adj[x] & ~high_good))
            for x, y in ((a, b), (b, a))
        ):
            required.append(sum(
                1 << index for index, mask in enumerate(masks)
                if mask & (1 << a) and mask & (1 << b)
            ))

    allows = []
    for mark, row in options:
        full_good = row.full_growth and not (row.support & ~adj[mark] & ~low_good)
        allowed = 0
        for i, mask in enumerate(masks):
            hits = (row.support & mask).bit_count()
            if hits > row.low_excess + 2:
                continue
            if full_good and hits == 1 and mask & (1 << mark):
                continue
            allowed |= 1 << i
        allows.append(allowed)
    return (1 << len(masks)) - 1, allows, required


def overlap_search(record, *, independence=13, coverage=False, row_filter=None, low_good_types=()):
    graph, memberships, pairs, isolated, label = record
    adj = explicit_adjacency(graph, memberships, pairs) + (0,) * isolated
    lows = label + (8,) * (14 - len(label))
    shape = HighProjection(adj, independence, isolate_count=0, upper_lows=lows)
    grades = tuple(h + c for h, c in zip(shape.degrees, lows, strict=True))
    marks = (-1, *(i for i, grade in enumerate(grades) if grade >= 7))
    low_good = sum(
        1 << i for i in range(14)
        if grades[i] >= 7 and (
            lows[i] == 8 or (grades[i], lows[i]) in low_good_types
            or not possible_append(shape, i, lows)
        )
    )
    sums = shape.sums(lows)
    options = [
        (i, row) for i in marks for row in rows_for(shape, i, lows, sums)
        if row_filter is None or row_filter(i, row)
    ]
    if coverage:
        all_masks, allows, required = coverage_masks(shape, lows, grades, low_good, options)
    else:
        all_masks, allows, required = 1, (1,) * len(options), ()

    def compatible(chooser, source):
        _, r = chooser
        mark, s = source
        return (
            mark == -1
            or not (r.support & (1 << mark))
            or (r.support & s.support & low_good).bit_count() <= s.slots + r.low_excess
        )

    domains = dict.fromkeys(marks, 0)
    for i, (mark, _) in enumerate(options):
        domains[mark] |= 1 << i

    @cache
    def compatibility_mask(index):
        entry = options[index]
        return sum(
            1 << i for i, other in enumerate(options)
            if entry[0] != other[0] and compatible(entry, other)
            and compatible(other, entry)
        )

    counts = Counter()

    def visit(remaining, masks):
        counts["nodes"] += 1
        if not remaining:
            return True
        mark = min(remaining, key=lambda v: remaining[v].bit_count())
        for i in vertices(remaining[mark]):
            available = masks & allows[i]
            if any(not (claim & available) for claim in required):
                counts["missing_low_pair"] += 1
                continue
            supported = compatibility_mask(i)
            rest = {v: domain & supported for v, domain in remaining.items() if v != mark}
            if not all(rest.values()):
                counts["overlap"] += 1
                continue
            if visit(rest, available):
                return True
        return False

    accepted = visit(domains, all_masks)
    HighProjection.patterns.cache_clear()
    return accepted, len(required), dict(counts)


def replay(independence):
    counts = Counter()
    seen = set()
    for geometry in allowed_geometries(EIGHT_SPOKE_COUNT):
        seen.update(screen_geometry(geometry, counts, independence=independence))
        HighProjection.patterns.cache_clear()
    expected_counts = EXPECTED_TWELVE if independence == 12 else EXPECTED_COUNTS
    expected_typed = 4 if independence == 12 else 132
    expected_overlap = () if independence == 12 else EXPECTED_OVERLAP
    if dict(counts) != expected_counts:
        raise ValueError(f"Unexpected rank census: {counts}")
    if len(seen) != expected_typed:
        raise ValueError(f"Unexpected count of exact typed projections: {len(seen)}")
    print("rank census:", dict(counts), "unique typed:", len(seen), flush=True)
    after_overlap = tuple(case for case in sorted(seen) if overlap_search(case, independence=independence)[0])
    if after_overlap != expected_overlap:
        raise ValueError(f"Unexpected overlap projections: {after_overlap}")
    print("after overlap:", after_overlap, flush=True)
    if not after_overlap:
        return
    survives, required, stats = overlap_search(after_overlap[1], coverage=True)
    if survives or required != 73:
        raise ValueError(f"Unexpected linked-center coverage result: {survives}, {required}")
    print("linked-center coverage rejected:", required, stats, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independence", type=int, choices=(12, 13), default=13)
    replay(parser.parse_args().independence)
