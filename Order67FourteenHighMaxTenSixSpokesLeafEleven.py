"""Rule out a width-five XI at an attached leaf among six eight-spoke marks."""

from collections import Counter
from itertools import combinations, permutations, product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import mask
from Order67TerminalScreen import vertices


PARTITIONS = ((3, 2, 0, 0), (3, 1, 1, 0), (2, 2, 1, 0), (2, 1, 1, 1))
EXPECTED_COUNTS = (
    {"geometries": 6},
    {"geometries": 5},
    {"geometries": 19, "optimistic": 1, "labels": 500, "fixed_rank": 1},
    {"geometries": 22, "optimistic": 3, "labels": 1650, "fixed_rank": 5},
)
EXPECTED_RECORDS = (
    ((32, 32, 192, 208, 8, 195, 44, 44), (2, 2, 1, 0), (7, 6, 7, 7)),
    ((32, 48, 192, 192, 66, 131, 28, 44), (2, 1, 1, 1), (7, 7, 7, 7)),
    ((32, 80, 160, 192, 2, 69, 42, 12), (2, 1, 1, 1), (7, 7, 7, 7)),
    ((32, 80, 160, 192, 130, 69, 42, 28), (2, 1, 1, 1), (6, 7, 7, 7)),
    ((32, 80, 160, 192, 130, 69, 42, 28), (2, 1, 1, 1), (7, 7, 6, 7)),
    ((32, 80, 160, 192, 130, 69, 42, 28), (2, 1, 1, 1), (7, 7, 7, 7)),
)


def relabel(graph, mapping):
    return tuple(mask(i for i, old in enumerate(mapping) if graph[v] & (1 << old)) for v in mapping)


def rooted_graphs(partition):
    """Enumerate the exact cut and all triangle-free edges on the omitted side."""
    symmetries = tuple(
        left + (4,) + right
        for left in permutations(range(4))
        if tuple(partition[i] for i in left) == partition
        for right in permutations(range(5, 8))
    )
    seen = set()
    for incidence in product(*(combinations(range(4, 8), 3 - d) for d in partition)):
        cut = [0] * 8
        for i, neighbors in enumerate(incidence):
            for j in neighbors:
                cut[i] |= 1 << j
                cut[j] |= 1 << i
        if tuple(cut[i].bit_count() for i in range(4, 8)) != (1, 2, 2, 2):
            continue
        possible = tuple((i, j) for i, j in combinations(range(4, 8), 2) if not cut[i] & cut[j])
        for edges in product((False, True), repeat=len(possible)):
            rows = cut.copy()
            for (i, j), present in zip(possible, edges, strict=True):
                if present:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            if any(rows[i] & (1 << j) and rows[i] & rows[j]
                   for i, j in combinations(range(4, 8), 2)):
                continue
            representative = min(relabel(rows, mapping) for mapping in symmetries)
            if representative not in seen:
                seen.add(representative)
                yield representative


def local_labels(graph, daughters, counts):
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[4:8])
    domains = tuple(range(max(0, 6 - h), min(7, 10 - h) + 1) for h in degrees)
    caps = (7,) * 4 + tuple(map(max, domains)) + (8,) * 6
    shape = HighProjection(adjacency, 13, isolate_count=0, upper_lows=caps)
    ranks = [shape.global_options]
    ranks.extend(tuple(row for row in shape.patterns(i, 7)
                       if row.n == 12 and row.support.bit_count() == 7) for i in range(4))
    ranks.extend(tuple(row for row in shape.patterns(i, 8)
                       if (row.n, row.support.bit_count()) in ((11, 5), (12, 7))) for i in range(8, 14))
    supports = {row.support: tuple(vertices(row.support)) for rows in ranks for row in rows}

    def allows_rows(lows):
        sums = {support: sum(lows[i] for i in chosen) for support, chosen in supports.items()}
        return all(shape.possible(rows, sums) for rows in ranks)

    if allows_rows(caps):
        counts["optimistic"] += 1
        for label in product(*domains):
            counts["labels"] += 1
            if allows_rows((7,) * 4 + label + (8,) * 6):
                counts["fixed_rank"] += 1
                yield label
    HighProjection.patterns.cache_clear()


def unattached_exit(graph, daughters, label):
    lows = (7,) * 4 + label
    for source in range(4, 8):
        if daughters[source] or graph[source].bit_count() != 3 or lows[source] != 7:
            continue
        old = tuple(vertices(graph[source]))
        d = sum(daughters[i] for i in old)
        deficit = sum(7 - lows[i] for i in old)
        if not 1 <= d <= 2 or deficit > d - 1:
            return source, d, deficit
    raise ValueError(f"Unexpected surviving label: {graph}, {daughters}, {label}")


def replay():
    profiles = []
    for partition, expected in zip(PARTITIONS, EXPECTED_COUNTS, strict=True):
        counts = Counter()
        daughters = partition + (1, 0, 0, 0)
        for graph in sorted(rooted_graphs(partition)):
            counts["geometries"] += 1
            for label in local_labels(graph, daughters, counts):
                profiles.append((graph, partition, label))
                print("excluded:", graph, label, "source, daughters, deficit:",
                      unattached_exit(graph, daughters, label), flush=True)
        if dict(counts) != expected:
            raise ValueError(f"Unexpected census for {partition}: {counts}")
        print(partition, dict(counts), flush=True)
    if tuple(sorted(profiles)) != EXPECTED_RECORDS:
        raise ValueError(f"Unexpected fixed-rank profiles: {profiles}")


if __name__ == "__main__":
    replay()
