"""Replay six eight-spoke marks with one isolate and no bare pair."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache, partial
from itertools import combinations
from math import prod

from Order67FourteenHighMaxTenElevenEightSpokes import basic_options, explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenNineEightSpokes import chunks
from Order67FourteenHighMaxTenSixSpokesPairIsolate import with_t_geometries
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import (
    FULL, NONMARKS, family_case, geometries, optimistic_rows, passing_labels, Projection, rank_labels,
)
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import mask, triangle_free_atlas
from Order67TerminalScreen import vertices
from order67_ten_eight_replay.projection import has_high_family


EXPECTED_NO_T = {
    "geometries": 120894, "top_maximum": 115598, "top_leaf": 87, "top_family": 28,
    "rank_geometries": 28, "roots": 112, "refined": 13, "labels": 281600, "local": 13,
}
EXPECTED_T2_RANKS = {
    "top_maximum": 114, "top_leaf": 11, "top_family": 8, "rank": 8,
    "refined": 4, "labels": 102400, "local": 16,
}
EXPECTED_T3 = {
    4: (141519, 0, 0), 5: (33470, 0, 0), 6: (4830, 0, 0), 7: (387, 1, 0), 8: (0, 0, 0),
}
LEAVES = tuple(range(8, 13))
MARK_CHOICES = {
    2: ((mask(LEAVES), 0),),
    3: tuple((mask(group), int(13 in group)) for group in combinations((*LEAVES, 13), 4)),
}


def batch_without_t(records):
    counts = Counter()
    local = set()
    for graph, daughters, pairs, degrees in records:
        counts["geometries"] += 1
        caps = tuple(min(6 if h == 3 else 7, 10 - h) for h in degrees)
        if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
            continue
        adjacency = explicit_adjacency(graph, daughters, pairs)
        if not optimistic_rows(
            graph, adjacency + (0,), pairs, caps, degrees, counts, isolate_count=1
        ):
            continue
        local.update((graph, daughters, pairs, 1, lows) for lows in rank_labels(
            adjacency, daughters, pairs, degrees, caps, counts, isolate_count=1
        ))
    return dict(counts), local


def replay_without_t(atlas, workers):
    counts = Counter()
    labels = set()
    records = geometries(atlas, 0, isolate_count=1)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for stats, cases in pool.map(batch_without_t, chunks(records, 64)):
            counts.update(stats)
            labels.update(cases)
        if dict(counts) != EXPECTED_NO_T or len(labels) != 6:
            raise ValueError(f"Unexpected no-T rank census: {counts}, {len(labels)} distinct")
        print("no T, rank:", dict(counts), "distinct:", len(labels), flush=True)
        if any(pool.map(family_case, sorted(labels))):
            raise ValueError("Unexpected joint no-T profile")
        print("no T, joint terminal profiles: 0", flush=True)


def t2_geometries(atlas):
    """Start with a two-nonmark T row and its exact pair of D choices."""
    seen = set()
    for graph in atlas:
        degrees = tuple(row.bit_count() for row in graph)
        choices = tuple(i for i, h in enumerate(degrees) if h == 4)
        for pair in combinations(choices, 2):
            support = mask(pair)
            if graph[pair[0]] & support:
                continue
            for source, degree in enumerate(degrees):
                if degree > 2 or graph[source] & ~support:
                    continue
                daughters = [2 - (row & support).bit_count() for row in graph]
                daughters[source] = 3 - degree
                for i in pair:
                    daughters[i] = 0
                if sum(daughters) != 5:
                    continue
                high = tuple(h + d for h, d in zip(degrees, daughters, strict=True))
                eligible = tuple(i for i, h in enumerate(high) if h == 3 and i != source)
                for count in range(len(eligible) + 1):
                    for others in combinations(eligible, count):
                        sources = tuple(sorted((source, *others)))
                        identity = graph, tuple(daughters), sources
                        if identity in seen:
                            continue
                        seen.add(identity)
                        caps = tuple(7 if i in sources else min(6 if h == 3 else 7, 10 - h)
                                     for i, h in enumerate(high))
                        yield (*identity, caps)


def t_rows(adjacency, caps, grades, sources, source, widths):
    old = adjacency[source]
    others = tuple(i for i in range(8) if i != source)
    for width in widths:
        for selected in combinations(others, width):
            t_count = sum(i in sources for i in selected)
            if (width == 2 and t_count) or (width == 3 and t_count < 2):
                continue
            nonmarks = mask(selected)
            if old & NONMARKS & ~nonmarks or any(adjacency[i] & nonmarks for i in selected):
                continue
            grade = sum(grades[i] for i in selected)
            deficit = sum(8 - caps[i] for i in selected)
            for marks, isolate in MARK_CHOICES[width]:
                floor = 9 * width + 2 + isolate
                if grade < floor or any(adjacency[i] & marks for i in selected):
                    continue
                support = nonmarks | marks
                if old & ~support:
                    continue
                crossings = [(adjacency[i] & support).bit_count()
                             for i in vertices(FULL ^ support) if i != source]
                if deficit + sum(max(0, 2 - q) for q in crossings) > 6:
                    continue
                if grade >= floor + sum(max(0, q - 2) for q in crossings):
                    yield support, 12, 5, 0, 2


def t_batch(records, *, widths):
    counts = Counter()
    joint = []
    for graph, daughters, sources, caps in records:
        counts["geometries"] += 1
        adjacency = explicit_adjacency(graph, daughters, 0) + (0,)
        grades = tuple(adjacency[i].bit_count() + caps[i] for i in range(8))
        rows = {}
        for i in sorted(sources, key=lambda v: -daughters[v]):
            options = tuple(t_rows(adjacency, caps, grades, sources, i, widths))
            if not options:
                break
            rows[i] = options
        if len(rows) != len(sources):
            continue
        counts["local"] += 1
        # Every choice in an actual T row is a mark, T, D, or R.
        if has_high_family(rows, FULL):
            joint.append((graph, daughters, sources, caps))
    return counts, joint


class TProjection(Projection):
    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source is not None and 0 <= source < 8 and low == 7 and self.degrees[source] == 3:
            return tuple(row for row in options if row.n == 12 and row.support.bit_count() + row.z == 7)
        return options


def rank_with_t(record):
    graph, daughters, sources, caps = record
    counts = Counter()
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:8])
    if not optimistic_rows(
        graph, adjacency + (0,), 0, caps, degrees, counts, isolate_count=1, maximum_nonmarks=4
    ):
        return counts, ()
    mark_lows = (8,) * 5
    top = caps + mark_lows
    shape = TProjection(adjacency, 13, isolate_count=1, upper_lows=top)
    representatives = tuple(8 + sum(daughters[:i]) for i, d in enumerate(daughters) if d)
    exact = ()
    if basic_options(shape, shape.sums(top), representatives) == 3:
        counts["rank"] += 1
        domains = tuple(
            (caps[i],) if i in sources else tuple(range(max(0, 6 - h), caps[i] + 1))
            for i, h in enumerate(degrees)
        )
        domains = tight_domains(shape, domains, mark_lows, representatives)
        if domains:
            counts["refined"] += 1
            counts["labels"] += prod(map(len, domains))
            exact = tuple((graph, daughters, 0, 1, lows) for lows in
                          passing_labels(shape, degrees, domains, representatives))
            counts["local"] += len(exact)
    TProjection.patterns.cache_clear()
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    return counts, exact


def joint_with_t(case):
    graph, daughters, _, _, lows = case
    sources = tuple(i for i, c in enumerate(lows) if c == 7 and graph[i].bit_count() + daughters[i] == 3)
    return family_case(case, t_sources=sources)


def t_census(pool, records, widths):
    counts = Counter()
    joint = []
    for stats, batch in pool.map(partial(t_batch, widths=widths), chunks(records, 96)):
        counts.update(stats)
        joint.extend(batch)
    return (counts["geometries"], counts["local"], len(joint)), joint


def replay_with_t(atlas, workers):
    with ProcessPoolExecutor(max_workers=workers) as pool:
        counts, joint = t_census(pool, t2_geometries(atlas), (2, 3))
        if counts != (633, 114, 114):
            raise ValueError(f"Unexpected T2 census: {counts}")
        print("T2, geometries, local, joint:", counts, flush=True)
        stages = Counter()
        local = set()
        for stats, cases in pool.map(rank_with_t, joint, chunksize=4):
            stages.update(stats)
            local.update(cases)
        if dict(stages) != EXPECTED_T2_RANKS or len(local) != 16:
            raise ValueError(f"Unexpected T2 exact ranks: {stages}, {len(local)} distinct")
        print("T2, exact ranks:", dict(stages), "distinct:", len(local), flush=True)
        if any(pool.map(joint_with_t, sorted(local))):
            raise ValueError("Unexpected joint T2 case")
        print("T2, joint terminal profiles: 0", flush=True)
        for count, expected in EXPECTED_T3.items():
            counts, _ = t_census(pool, with_t_geometries(atlas, count, daughter_total=5), (3,))
            if counts != expected:
                raise ValueError(f"Unexpected T3 census at {count} T: {counts}")
            print(f"T3 only, {count} T, geometries, local, joint:", counts, flush=True)


def replay(workers):
    atlas = triangle_free_atlas(8)
    if len(atlas) != 410:
        raise ValueError(f"Unexpected nonmark atlas size: {len(atlas)}")
    replay_without_t(atlas, workers)
    replay_with_t(atlas, workers)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    replay(parser.parse_args().workers)
