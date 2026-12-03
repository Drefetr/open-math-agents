"""Replay three distinct mates for five marks with one bare pair and no isolates."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenFiveSpokesPairDouble import MARK_LOWS, PAIR, SIZE, PairProjection, top_check
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import automorphisms
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas


EXPECTED = {
    "geometries": 86458, "grade_ten_possible": 86307, "top_maximum": 42844,
    "top_leaf": 498, "top_forced_t": 498, "top_family": 114,
}


def daughter_placements(graph):
    """Take one triple of distinct daughter mates from each orbit."""
    symmetries = tuple(automorphisms(graph))
    seen = set()
    for group in combinations(range(SIZE), 3):
        daughters = tuple(int(i in group) for i in range(SIZE))
        if daughters in seen:
            continue
        seen.update(tuple(daughters[i] for i in permutation) for permutation in symmetries)
        yield daughters


def optimistic_graph(graph):
    counts = Counter()
    retained = []
    for daughters in daughter_placements(graph):
        stats, record = top_check((graph, daughters, 0))
        counts.update(stats)
        if record is not None:
            retained.append(record)
    return counts, retained


def check_exact(case):
    graph, daughters, rooted_xi, maxima = case
    adjacency = explicit_adjacency(graph, daughters, 1)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    projection = PairProjection(adjacency, caps, rooted_xi, frozenset(maxima))
    domains = tuple(tuple(range(max(0, 6 - h), c + 1)) for h, c in zip(degrees, caps, strict=True))
    # The daughters have distinct mates; the two endpoints are symmetric locally.
    first_leaves = (*range(SIZE, SIZE + 3), PAIR[0])
    refined = tight_domains(projection, domains, MARK_LOWS, first_leaves)
    if refined:
        raise ValueError(f"Unexpected refined spoke domains for {case}: {refined}")
    PairProjection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay(workers):
    atlas = triangle_free_atlas(SIZE)
    if len(atlas) != 1897:
        raise ValueError(f"Unexpected nonmark atlas size {len(atlas)}")
    counts = Counter()
    seeds = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for index, (stats, records) in enumerate(pool.map(optimistic_graph, atlas, chunksize=2), 1):
            counts.update(stats)
            seeds.extend(records)
            if index % 400 == 0:
                print(f"Scanned {index} of {len(atlas)} atlas graphs", flush=True)
        if counts != EXPECTED or len(seeds) != EXPECTED["top_family"]:
            raise ValueError(f"Unexpected optimistic counts {dict(counts)} and {len(seeds)} shapes")
        print(f"Optimistic census on {len(atlas)} graphs: {dict(counts)}", flush=True)
        for _ in pool.map(check_exact, seeds, chunksize=2):
            pass
    print(f"Exact refinement rejected all {len(seeds)} joint optimistic geometries.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    replay(parser.parse_args().workers)
