"""High projection and directed overlap for eleven eight-spoke highs."""

import argparse
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import sys
from typing import NamedTuple

for directory in Path(__file__).resolve().parents:
    if (directory / "Order67FourteenHighMaxTenSixIsolates.py").is_file():
        sys.path.insert(0, str(directory))
        break

from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import compositions
from Order67TerminalScreen import FLOOR, vertices


EXPECTED_COUNTS = {
    "shapes": 959,
    "maximum": 957,
    "isolates": 957,
    "leaves": 24,
    "grade_ten_roots": 53,
    "refined": 14,
    "labels": 273,
    "local": 14,
}
EXPECTED_TWELVE = {
    "shapes": 959,
    "maximum": 959,
    "isolates": 959,
    "leaves": 11,
    "grade_ten_roots": 22,
}
EXPECTED_FAMILIES = (
    ((0, 0, 0), (1, 3, 3), 2, 0, (7, 7, 7)),
    ((0, 0, 0), (2, 2, 3), 1, 2, (7, 7, 7)),
    ((0, 0, 0), (2, 2, 3), 2, 0, (7, 7, 7)),
    ((0, 0, 0), (2, 2, 4), 1, 1, (7, 7, 6)),
    ((0, 0, 0), (2, 3, 3), 1, 1, (7, 7, 7)),
    ((0, 0, 0), (2, 3, 4), 1, 0, (7, 7, 6)),
    ((0, 0, 0), (3, 3, 3), 1, 0, (7, 7, 7)),
    ((0, 4, 2), (3, 1, 3), 2, 0, (7, 7, 6)),
)


def allowed_geometries(mark_count=11):
    outside_count = 14 - mark_count
    for graph in triangle_free_atlas(outside_count):
        automorphisms = tuple(
            mapping
            for mapping in permutations(range(outside_count))
            if all(
                sum(1 << mapping[u] for u in vertices(graph[v])) == graph[mapping[v]]
                for v in range(outside_count)
            )
        )
        for pairs in range(mark_count // 2 + 1):
            for attached in range(mark_count + 1 - 2 * pairs):
                if not (pairs or attached):
                    continue
                isolated = mark_count - 2 * pairs - attached
                for memberships in compositions(attached, outside_count):
                    if any(
                        tuple(memberships[i] for i in mapping) < memberships
                        for mapping in automorphisms
                    ):
                        continue
                    degrees = tuple(
                        row.bit_count() + count
                        for row, count in zip(graph, memberships, strict=True)
                    )
                    if 3 <= max(degrees) <= 10:
                        yield graph, memberships, pairs, isolated, degrees


def explicit_adjacency(graph, memberships, pairs):
    adj = list(graph)
    for i, count in enumerate(memberships):
        for _ in range(count):
            adj[i] |= 1 << len(adj)
            adj.append(1 << i)
    for _ in range(pairs):
        end = len(adj)
        adj.extend((1 << (end + 1), 1 << end))
    return tuple(adj)


def basic_options(shape, sums, first_leaves):
    if not shape.possible(shape.global_options, sums):
        return 0
    if shape.isolate_count and not shape.possible(shape.isolated_options, sums):
        return 1
    if any(not shape.possible(shape.patterns(v, 8), sums) for v in first_leaves):
        return 2
    return 3


def tight_domains(shape, domains, mark_lows, first_leaves):
    while True:
        sums = shape.sums(tuple(map(max, domains)) + mark_lows)
        if basic_options(shape, sums, first_leaves) < 3:
            return ()
        res = tuple(
            tuple(c for c in domain if h + c == 6 or shape.possible(shape.patterns(i, c), sums))
            for i, (h, domain) in enumerate(zip(shape.degrees, domains))
        )
        if not all(res):
            return ()
        if res == domains:
            return res
        domains = res


def screen_geometry(record, counts, *, independence=13):
    graph, memberships, pairs, isolated, degrees = record
    counts["shapes"] += 1
    adj = explicit_adjacency(graph, memberships, pairs)
    outside_count = len(graph)
    mark_lows = (8,) * (len(adj) - outside_count)
    caps = tuple(min(7, 10 - h) for h in degrees)
    top = caps + mark_lows
    shape = HighProjection(adj, independence, isolate_count=isolated, upper_lows=top)
    first_leaves = tuple(
        outside_count + sum(memberships[:i]) for i, x in enumerate(memberships) if x
    )
    if pairs:
        first_leaves += (len(adj) - 2 * pairs,)
    level = basic_options(shape, shape.sums(top), first_leaves)
    counts.update(("maximum", "isolates", "leaves")[:level])
    if level < 3:
        return

    for root, (degree, low) in enumerate(zip(degrees, caps, strict=True)):
        if degree + low < 10:
            continue
        counts["grade_ten_roots"] += 1
        domains = tuple(
            (caps[v],) if v == root else tuple(range(max(0, 6 - h), caps[v] + 1))
            for v, h in enumerate(degrees)
        )
        domains = tight_domains(shape, domains, mark_lows, first_leaves)
        if not domains:
            continue
        counts["refined"] += 1
        for label in product(*domains):
            counts["labels"] += 1
            sums = shape.sums(label + mark_lows)
            if basic_options(shape, sums, first_leaves) < 3:
                continue
            if any(
                h + c > 6 and not shape.possible(shape.patterns(i, c), sums)
                for i, (h, c) in enumerate(zip(degrees, label, strict=True))
            ):
                continue
            counts["local"] += 1
            yield graph, memberships, pairs, isolated, label


def possible_append(shape, mark, lows, *, high=False):
    """Relax the identity of one independent append and test the terminal ranks."""
    h = shape.degrees[mark]
    c = lows[mark]
    for n in range(max(9, h + c + 1), shape.order + 1):
        moves = n - h - c - 1
        for support, t, base, excess, _, crosses, top in shape.contexts:
            if support & (1 << mark):
                continue
            lost = h - crosses[mark]
            if lost > moves or t > h + int(high) + 2 * moves - lost:
                continue
            r = max(0, c - moves + lost)
            if r + t > n:
                continue
            off_center = excess - max(0, crosses[mark] - 2)
            center = max(0, crosses[mark] + r - 2)
            if 5 * n + base + top >= FLOOR[n] + off_center + center:
                return True
    return False


class Row(NamedTuple):
    support: int
    low_excess: int
    slots: int


def rows_for(shape, mark, lows, sums):
    result = set()
    if mark == -1:
        for row in shape.available(shape.patterns(-1, 0), sums):
            result.add(Row(row.support, sums[row.support] - row.raw_floor, 0))
        return tuple(sorted(result))
    grade = lows[mark] + shape.degrees[mark]
    for row in shape.available(shape.patterns(mark, lows[mark]), sums):
        moves = row.n - grade
        t = row.support.bit_count()
        lost_lows = max(0, lows[mark] - (row.n - t))
        slots = 2 * moves - lost_lows
        result.add(Row(row.support, sums[row.support] - row.raw_floor, slots))
    return tuple(sorted(result))


def overlap_search(record):
    graph, memberships, pairs, isolated, label = record
    adj = explicit_adjacency(graph, memberships, pairs) + (0,) * isolated
    lows = label + (8,) * 11
    shape = HighProjection(adj, 13, isolate_count=0, upper_lows=lows)
    grades = tuple(h + c for h, c in zip(shape.degrees, lows, strict=True))
    marks = (-1, *(i for i, grade in enumerate(grades) if grade >= 7))
    low_good = sum(
        1 << i
        for i in range(14)
        if grades[i] >= 7 and (lows[i] == 8 or not possible_append(shape, i, lows))
    )
    sums = shape.sums(lows)
    options = [(i, row) for i in marks for row in rows_for(shape, i, lows, sums)]

    def compatible(chooser, source):
        _, r = chooser
        mark, s = source
        return (
            mark == -1
            or not (r.support & (1 << mark))
            or (r.support & s.support & low_good).bit_count() <= s.slots + r.low_excess
        )

    ok = []
    domains = dict.fromkeys(marks, 0)
    for index, entry in enumerate(options):
        mark = entry[0]
        domains[mark] |= 1 << index
        ok.append(sum(
            1 << i
            for i, other in enumerate(options)
            if mark != other[0] and compatible(entry, other) and compatible(other, entry)
        ))

    rejects = 0
    nodes = 0

    def visit(remaining):
        nonlocal nodes, rejects
        nodes += 1
        if not remaining:
            return True
        mark = min(remaining, key=lambda v: remaining[v].bit_count())
        for i in vertices(remaining[mark]):
            rest = {v: domain & ok[i] for v, domain in remaining.items() if v != mark}
            if not all(rest.values()):
                rejects += 1
            elif visit(rest):
                return True
        return False

    accepted = visit(domains)
    HighProjection.patterns.cache_clear()
    return low_good.bit_count(), nodes, rejects, accepted


def replay(independence):
    counts = Counter()
    seen = set()
    for geometry in allowed_geometries():
        seen.update(screen_geometry(geometry, counts, independence=independence))
        HighProjection.patterns.cache_clear()
    expected_counts = EXPECTED_TWELVE if independence == 12 else EXPECTED_COUNTS
    expected_families = () if independence == 12 else EXPECTED_FAMILIES
    if dict(counts) != expected_counts:
        raise ValueError(f"Unexpected rank census: {counts}")
    if tuple(sorted(seen)) != expected_families:
        raise ValueError(f"Unexpected typed projections: {seen}")
    print("rank census:", dict(counts), "unique typed:", len(seen), flush=True)
    for record in sorted(seen):
        distinct_good, nodes, rejects, accepted = overlap_search(record)
        print(record, (distinct_good, nodes, rejects, accepted), flush=True)
        if accepted:
            raise ValueError(f"Surviving overlap family: {record}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independence", type=int, choices=(12, 13), default=13)
    replay(parser.parse_args().independence)
