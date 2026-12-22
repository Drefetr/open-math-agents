"""Replay six eight-spoke marks with one bare pair and no isolates."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighMaxTenNineEightSpokes import chunks
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import (
    Projection, automorphisms, family_case, optimistic_rows, rank_labels,
)
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import compositions


EXPECTED_COUNTS = {
    "geometries": 19844, "top_maximum": 15819, "top_leaf": 1032, "top_family": 1032,
    "rank_geometries": 1032, "roots": 5255, "refined": 79, "labels": 4496500, "local": 85,
}


def geometries(atlas):
    placements = tuple(d for d in compositions(4, 8) if max(d) <= 2)
    for graph in atlas:
        degrees = tuple(row.bit_count() for row in graph)
        if max(degrees) == 0:
            continue
        symmetries = tuple(automorphisms(graph))
        seen = set()
        for daughters in placements:
            if daughters in seen or any(d == 2 and h > 1 for h, d in zip(degrees, daughters, strict=True)):
                continue
            high = tuple(h + d for h, d in zip(degrees, daughters, strict=True))
            if max(high) < 3:
                continue
            seen.update(tuple(daughters[i] for i in symmetry) for symmetry in symmetries)
            yield graph, daughters, high


class PairProjection(Projection):
    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is not None and 0 <= source < 8 and (self.degrees[source], low) == (3, 7):
            return tuple(row for row in rows if row.n == 12 and row.support.bit_count() == 7)
        return rows


def rank_batch(records):
    counts = Counter()
    labels = set()
    for graph, daughters, degrees in records:
        counts["geometries"] += 1
        caps = tuple(min(7, 10 - h) for h in degrees)
        adjacency = explicit_adjacency(graph, daughters, 1)
        if not optimistic_rows(
            graph, adjacency, 1, caps, degrees, counts, isolate_count=0,
            maximum_nonmarks=4, maximum_set_nonmarks=6, require_paired_endpoint=True
        ):
            continue
        labels.update((graph, daughters, 1, 0, lows) for lows in rank_labels(
            adjacency, daughters, 1, degrees, caps, counts, isolate_count=0,
            projection_type=PairProjection, label_search=supported_labels
        ))
    return dict(counts), labels


def joint_case(case):
    graph, daughters, _, _, lows = case
    sources = tuple(i for i, c in enumerate(lows) if c == 7 and graph[i].bit_count() + daughters[i] == 3)
    return family_case(case, t_sources=sources)


def replay(workers):
    atlas = triangle_free_atlas(8)
    if len(atlas) != 410:
        raise ValueError(f"Unexpected nonmark atlas size: {len(atlas)}")
    counts = Counter()
    local = set()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for stats, cases in pool.map(rank_batch, chunks(geometries(atlas), 64)):
            counts.update(stats)
            local.update(cases)
        if dict(counts) != EXPECTED_COUNTS or len(local) != 14:
            raise ValueError(f"Unexpected rank census: {counts}, {len(local)} distinct")
        print("rank:", dict(counts), "distinct:", len(local), flush=True)
        if any(pool.map(joint_case, sorted(local))):
            raise ValueError("Unexpected joint terminal profile")
        print("joint terminal profiles: 0", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    replay(parser.parse_args().workers)
