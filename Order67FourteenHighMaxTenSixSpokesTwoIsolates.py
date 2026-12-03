"""Replay six eight-spoke marks with two isolates and at most one bare pair."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import permutations, product
from math import prod

from Order67FourteenHighMaxTenElevenEightSpokes import basic_options, explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenNineEightSpokes import chunks
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import mask, triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import compositions
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


FULL = (1 << 14) - 1
NONMARKS = (1 << 8) - 1
MARKS = FULL ^ NONMARKS


@cache
def mark_choices(pairs, isolate_count, maximum_nonmarks, require_paired_endpoint=False):
    first_isolate = 14 - isolate_count
    pair = 3 << (first_isolate - 2)
    isolates = FULL ^ ((1 << first_isolate) - 1)
    return tuple(
        (choice, choice.bit_count(), (choice & isolates).bit_count())
        for choice in range(0, 1 << 14, 1 << 8)
        if (not pairs or (choice & pair) != pair)
        and (not require_paired_endpoint or choice & pair)
        and choice.bit_count() >= min(4, 7 - maximum_nonmarks)
    )


EXPECTED_COUNTS = {
    0: {
        "geometries": 57124, "top_maximum": 52931, "top_leaf": 3, "top_family": 3,
        "rank_geometries": 3, "roots": 11, "refined": 2, "labels": 40960, "local": 10,
    },
    1: {
        "geometries": 7765, "top_maximum": 4865, "top_leaf": 1, "top_family": 1,
        "rank_geometries": 1, "roots": 2,
    },
}
EXPECTED_DISTINCT = {0: 5, 1: 0}


def automorphisms(graph):
    """Enumerate graph symmetries within invariant degree classes."""
    degrees = tuple(row.bit_count() for row in graph)
    blocks = {}
    for i, row in enumerate(graph):
        color = degrees[i], tuple(sorted(degrees[j] for j in vertices(row)))
        blocks.setdefault(color, []).append(i)
    positions = tuple(i for block in blocks.values() for i in block)
    for choices in product(*(permutations(block) for block in blocks.values())):
        mapping = [0] * len(graph)
        for i, j in zip(positions, (v for block in choices for v in block), strict=True):
            mapping[i] = j
        bits = tuple(1 << j for j in mapping)
        if all(sum(bits[j] for j in vertices(row)) == graph[mapping[i]]
               for i, row in enumerate(graph)):
            yield tuple(mapping)


def geometries(atlas, pairs, isolate_count=2):
    for graph in atlas:
        symmetry = tuple(automorphisms(graph))
        seen = set()
        for daughters in compositions(6 - isolate_count - 2 * pairs, 8):
            if max(daughters) > 3 or daughters in seen:
                continue
            seen.update(tuple(daughters[i] for i in mapping) for mapping in symmetry)
            degrees = tuple(row.bit_count() + d for row, d in zip(graph, daughters, strict=True))
            if 3 <= max(degrees) <= 10:
                yield graph, daughters, pairs, degrees


def optimistic_rows(graph, adjacency, pairs, caps, degrees, counts, *, isolate_count=2,
                    maximum_nonmarks=3, maximum_set_nonmarks=8, require_paired_endpoint=False):
    first_isolate = 14 - isolate_count
    leaves = tuple(range(8, first_isolate))
    attached = tuple(range(8, first_isolate - 2 * pairs))
    leaf_rows = {i: [] for i in leaves}
    maximum_rows = []
    for selected in independent_masks(graph, NONMARKS):
        width = selected.bit_count()
        chosen = tuple(vertices(selected))
        barred = mask(j for j in attached if adjacency[j] & selected)
        grade = sum(degrees[i] + caps[i] for i in chosen)
        deficit = sum(8 - caps[i] for i in chosen)
        for marks, count, isolates in mark_choices(
            pairs, isolate_count, maximum_nonmarks, require_paired_endpoint
        ):
            if marks & barred:
                continue
            t = width + count
            grade_sum = grade + 9 * count - isolates
            raw_maximum = grade_sum + 5 * (13 - t)
            maximum = (
                count >= 4 and width <= maximum_set_nonmarks
                and t <= 13 and raw_maximum >= 95 and deficit <= t - 2
            )
            leaf = t == 7 and 2 <= width <= maximum_nonmarks and grade_sum >= 63 and deficit <= 6
            if not (maximum or leaf):
                continue
            support = selected | marks
            crossings = {
                i: (adjacency[i] & support).bit_count() for i in vertices(FULL ^ support)
            }
            excess = sum(max(0, q - 2) for q in crossings.values())
            shortage = sum(max(0, 2 - q) for q in crossings.values())
            if maximum and deficit + shortage <= t - 2 and raw_maximum >= 95 + excess:
                maximum_rows.append((support, 13, 0, raw_maximum - 95 - excess, 0))
            if leaf and grade_sum >= 63 + excess and deficit + shortage <= 7:
                # One crossing retains the source's mate. Its own shortage is one.
                for i in leaves:
                    if crossings.get(i) == 1:
                        leaf_rows[i].append((support, 12, 5, grade_sum - 63 - excess, 3))
    if not maximum_rows:
        return False
    counts["top_maximum"] += 1
    if not all(leaf_rows.values()):
        return False
    counts["top_leaf"] += 1
    # Source number 14 is never chosen and represents the unmarked maximum.
    if not has_high_family({14: tuple(maximum_rows), **leaf_rows}, MARKS):
        return False
    counts["top_family"] += 1
    return True


class Projection(HighProjection):
    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source is None and self.adj[-1] & MARKS:
            return tuple(row for row in options if row.n <= 12)
        if source is not None and source >= 8:
            return tuple(row for row in options if row.n == 12 and row.support.bit_count() + row.z == 7)
        return options


def passing_labels(shape, degrees, domains, representatives):
    # Only compute sums on supports used by at least one exact-label rank option.
    groups = [shape.global_options, shape.isolated_options]
    groups.extend(shape.patterns(i, 8) for i in representatives)
    groups.extend(shape.patterns(i, c) for i, domain in enumerate(domains)
                  for c in domain if degrees[i] + c > 6)
    supports = {row.support: tuple(vertices(row.support)) for rows in groups for row in rows}
    for label in product(*domains):
        lows = label + (8,) * (len(shape.adj) - len(label))
        sums = {support: sum(lows[i] for i in chosen) for support, chosen in supports.items()}
        if basic_options(shape, sums, representatives) < 3:
            continue
        if all(h + c == 6 or shape.possible(shape.patterns(i, c), sums)
               for i, (h, c) in enumerate(zip(degrees, label, strict=True))):
            yield label


def rank_labels(adjacency, daughters, pairs, degrees, caps, counts, *, isolate_count=2,
                projection_type=Projection, label_search=passing_labels):
    mark_lows = (8,) * (6 - isolate_count)
    shape = projection_type(adjacency, 13, isolate_count=isolate_count, upper_lows=caps + mark_lows)
    representatives = tuple(8 + sum(daughters[:i]) for i, d in enumerate(daughters) if d)
    if pairs:
        representatives += (len(adjacency) - 2 * pairs,)
    if basic_options(shape, shape.sums(caps + mark_lows), representatives) == 3:
        counts["rank_geometries"] += 1
        for root, (h, c) in enumerate(zip(degrees, caps, strict=True)):
            if h + c != 10:
                continue
            counts["roots"] += 1
            domains = tuple(
                (caps[i],) if i == root else tuple(range(max(0, 6 - degree), caps[i] + 1))
                for i, degree in enumerate(degrees)
            )
            domains = tight_domains(shape, domains, mark_lows, representatives)
            if not domains:
                continue
            counts["refined"] += 1
            counts["labels"] += prod(map(len, domains))
            for label in label_search(shape, degrees, domains, representatives):
                counts["local"] += 1
                yield label
    if projection_type is not Projection:
        projection_type.patterns.cache_clear()
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def rank_batch(records):
    counts = Counter()
    cases = set()
    for graph, daughters, pairs, degrees in records:
        counts["geometries"] += 1
        caps = tuple(min(6 if h == 3 else 7, 10 - h) for h in degrees)
        if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
            continue
        adjacency = explicit_adjacency(graph, daughters, pairs)
        if not optimistic_rows(graph, adjacency + (0, 0), pairs, caps, degrees, counts):
            continue
        cases.update((graph, daughters, pairs, 2, label)
                     for label in rank_labels(adjacency, daughters, pairs, degrees, caps, counts))
    return dict(counts), cases


def family_case(case, *, coverage=False, t_sources=()):
    first_isolate = 14 - case[3]

    def row_filter(source, row):
        if 8 <= source < first_isolate or source in t_sources:
            return row.order == 12 and row.support.bit_count() == 7
        return source < first_isolate or not case[2] or row.order <= 12

    return overlap_search(case, coverage=coverage, row_filter=row_filter,
                          low_good_types=((9, 7), (10, 6), (10, 7)))[0]


def replay(workers):
    atlas = triangle_free_atlas(8)
    if len(atlas) != 410:
        raise ValueError(f"Unexpected nonmark atlas size: {len(atlas)}")
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for pairs in (0, 1):
            counts = Counter()
            cases = set()
            for stats, records in pool.map(rank_batch, chunks(geometries(atlas, pairs), 64)):
                counts.update(stats)
                cases.update(records)
            if dict(counts) != EXPECTED_COUNTS[pairs] or len(cases) != EXPECTED_DISTINCT[pairs]:
                raise ValueError(f"Unexpected {pairs}-pair census: {counts}, {len(cases)} distinct")
            print(f"{pairs} pairs:", dict(counts), "distinct:", len(cases), flush=True)
            if any(pool.map(family_case, sorted(cases))):
                raise ValueError(f"Unexpected joint terminal family at {pairs} pairs")
            print("joint terminal families: 0", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    replay(parser.parse_args().workers)
