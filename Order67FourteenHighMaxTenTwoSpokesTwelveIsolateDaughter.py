"""Centered daughter cuts for two eight-spoke marks, a leaf and an isolate."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import vertices


W = (1 << 12) - 1
DAUGHTER, ISOLATE = 12, 13
MARKS = (1 << DAUGHTER) | (1 << ISOLATE)
DAUGHTERS = (1,) + (0,) * 11
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
EXPECTED = {
    "XI": (10, 197, 22632, 12),
    "XII6": (1, 5, 499, 0),
    "XII7": (34, 3744, 38983, 27),
}


def root_profiles(rank):
    """The selected W labels and their extra deficit beyond one per W."""
    if rank == "XI":
        types = tuple(product((9, 10), (0, 1)))
        for a in types:
            for rest in combinations_with_replacement(types, 4):
                selected = (a, *rest)
                grade = sum(b for b, _ in selected)
                delta = sum(d for _, d in selected)
                if grade >= 49 and delta <= 1:
                    yield selected
    elif rank == "XII6":
        # Raw needs grade 50 on W. Retaining six old lows would raise the
        # centered floor above the raw ceiling, so exactly five remain.
        yield ((10, 0),) * 5
    else:
        for a in range(8, 11):
            for rest in combinations_with_replacement(range(7, 11), 5):
                if a + sum(rest) >= 55:
                    yield tuple((b, 0) for b in (a, *rest))


def column_profiles(rank, selected):
    """Omitted W crossings after removing the daughter's edge to its mate."""
    grade = sum(b for b, _ in selected)
    delta = sum(d for _, d in selected)
    if rank == "XI":
        for columns in combinations_with_replacement(range(1, 4), 7):
            if (
                sum(columns) == grade - 36 + delta
                and columns.count(1) <= 1 - delta
                and columns.count(3) <= grade - 49
            ):
                yield columns
    elif rank == "XII6":
        yield (2,) * 7
    else:
        for columns in combinations_with_replacement(range(2, 7), 6):
            if sum(columns) == grade - 43:
                yield columns


class Root:
    def __init__(self, rank, selected):
        self.rank = rank
        self.selected = selected
        self.width = len(selected)
        self.mask = (1 << self.width) - 1
        self.root = self.mask if rank == "XI" else self.mask | (1 << ISOLATE)
        self.pinned = tuple(i for i, kind in enumerate(selected) if kind == (10, 0))
        self.degrees = tuple(
            grade - 7 + deficit - (i == 0)
            for i, (grade, deficit) in enumerate(selected)
        )
        self.labels = tuple((i == 0, 1, *kind) for i, kind in enumerate(selected)) + (
            (0, 0, 0, 0),
        ) * (12 - self.width)
        groups = defaultdict(list)
        for i in range(1, self.width):
            groups[selected[i]].append(i)
        tables = []
        for images in product(*(permutations(group) for group in groups.values())):
            perm = list(range(self.width))
            for source, target in zip(groups.values(), images, strict=True):
                for i, j in zip(source, target, strict=True):
                    perm[i] = j
            tables.append(
                tuple(
                    sum(1 << perm[i] for i in vertices(bits))
                    for bits in range(1 << self.width)
                )
            )
        self.tables = tuple(tables)

    def key(self, cut):
        """Fix the mate and permute only equal selected types and omitted W."""
        columns = cut[self.width :]
        return min(
            tuple(sorted(table[column] for column in columns)) for table in self.tables
        )

    def caps(self, graph):
        fixed = tuple(7 - d for _, d in self.selected)
        return fixed + tuple(
            min(
                6 if graph[i].bit_count() == 3 and graph[i] & 1 else 7,
                10 - graph[i].bit_count(),
            )
            for i in range(self.width, 12)
        )

    def choices(self, cut):
        return tuple(
            (
                x,
                tuple(
                    s
                    for s in weights_five(x)
                    if not cut[x] & ~s and all(not cut[v] & s for v in vertices(s))
                ),
            )
            for x in self.pinned
        )

    def completions(self, cut, counts):
        """Prune when further edges cannot restore a T retained-low budget."""
        graph = list(cut)
        edges = tuple(
            (u, v)
            for u, v in combinations(range(self.width, 12), 2)
            if not cut[u] & cut[v]
        )
        old = tuple(tuple(vertices(cut[x])) for x in self.pinned)

        def visit(start):
            caps = self.caps(graph)
            if min(caps) < 0 or any(
                sum(7 - caps[v] for v in neighbors) > 1 for neighbors in old
            ):
                counts["partial prunes"] += 1
                return
            yield tuple(graph), caps
            for index in range(start, len(edges)):
                u, v = edges[index]
                if graph[u] & graph[v]:
                    continue
                graph[u] |= 1 << v
                graph[v] |= 1 << u
                yield from visit(index + 1)
                graph[u] ^= 1 << v
                graph[v] ^= 1 << u

        yield from visit(0)

    def gate(self, graph, caps, domains):
        """Optimistic full-XII T rows select both marks and retain old highs."""
        grade = tuple(
            row.bit_count() + c + (i == 0)
            for i, (row, c) in enumerate(zip(graph, caps, strict=True))
        )
        for source, supports in domains:
            for support in supports:
                chosen = tuple(vertices(support))
                if any(graph[v] & support for v in chosen):
                    continue
                deficit = sum(7 - caps[v] for v in chosen)
                if deficit > 1:
                    continue
                omitted = W & ~(support | (1 << source))
                cut = tuple(
                    (graph[v] & support).bit_count() + (v == 0)
                    for v in vertices(omitted)
                )
                shortage = sum(max(0, 2 - n) for n in cut)
                excess = sum(max(0, n - 2) for n in cut)
                if (
                    deficit + shortage <= 1
                    and sum(grade[v] for v in chosen) >= 48 + excess
                ):
                    break
            else:
                return False
        return True

    def allowed(self, source, degree, low, order, support):
        if source == DAUGHTER:
            return order == (11 if self.rank == "XI" else 12) and support == self.root
        if source >= 0 and (degree, low) == (3, 7):
            return order == 12 and support.bit_count() == 7 and support & MARKS == MARKS
        return True


@cache
def weights_five(source):
    return tuple(
        sum(1 << v for v in chosen)
        for chosen in combinations((v for v in range(1, 12) if v != source), 5)
    )


class Projection(HighProjection):
    def __init__(self, adj, caps, root):
        self.root = root
        super().__init__(adj, 12, isolate_count=0, upper_lows=(*caps, 8, 8))

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None or source < 0:
            return rows
        return tuple(
            row
            for row in rows
            if self.root.allowed(source, self.degrees[source], low, row.n, row.support)
        )


def audit_gate(root, graph, caps, direct):
    adj = explicit_adjacency(graph, DAUGHTERS, 0) + (0,)
    projection = Projection(adj, caps, root)
    try:
        sums = projection.sums((*caps, 8, 8))
        expected = all(
            projection.possible(projection.patterns(i, 7), sums) for i in root.pinned
        )
        if direct != expected:
            raise ValueError(
                f"Gate mismatch at {root.rank}, {root.selected}, {graph}, {caps}"
            )
    finally:
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()


def refine(root, graph, caps, counts):
    adj = explicit_adjacency(graph, DAUGHTERS, 0) + (0,)
    shape = Projection(adj, caps, root)
    degrees = shape.degrees[:12]
    ranges = tuple(
        (caps[i],) if i < root.width else tuple(range(max(0, 6 - h), caps[i] + 1))
        for i, h in enumerate(degrees)
    )
    try:
        domains = tight_domains(shape, ranges, (8, 8), (DAUGHTER, ISOLATE))
        if not domains:
            return
        counts["refined"] += 1
        for label in supported_labels(shape, degrees, domains, (DAUGHTER, ISOLATE)):
            counts["local"] += 1
            lows = (*label, 8, 8)
            record = graph, DAUGHTERS, 0, 1, label

            def row_filter(i, row):
                return root.allowed(
                    i, shape.degrees[i], lows[i], row.order, row.support
                )

            args = dict(
                independence=12, row_filter=row_filter, low_good_types=GOOD_TYPES
            )
            if overlap_search(record, **args)[0]:
                counts["joint"] += 1
                covered, pairs, stats = overlap_search(record, coverage=True, **args)
                counts["covered"] += covered
                if covered:
                    raise ValueError(
                        f"Unexpected covered candidate: {graph}, {label}, {pairs}, {stats}"
                    )
    finally:
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()


def replay(rank, index, audit):
    profile = tuple(root_profiles(rank))[index]
    root = Root(rank, profile)
    cuts, graphs = set(), set()
    counts = Counter()
    for margins in column_profiles(rank, profile):
        if sum(margins) != sum(root.degrees):
            raise ValueError((profile, margins))
        for cut in bipartite_cuts(root.degrees, margins):
            counts["labeled cuts"] += 1
            key = root.key(cut)
            if key in cuts:
                continue
            cuts.add(key)
            counts["rooted cuts"] += 1
            choices = root.choices(cut)
            if any(not domain for _, domain in choices):
                counts["empty cut"] += 1
                continue
            for graph, caps in root.completions(cut, counts):
                counts["completed"] += 1
                direct = root.gate(graph, caps, choices)
                if audit and counts["completed"] % 251 == 1:
                    audit_gate(root, graph, caps, direct)
                    counts["audited"] += 1
                if not direct:
                    continue
                counts["passing completions"] += 1
                key = canonical(graph, labels=root.labels)
                if key in graphs:
                    continue
                graphs.add(key)
                counts["optimistic"] += 1
                refine(root, graph, caps, counts)
            if counts["rooted cuts"] % 50 == 0:
                print(rank, index, dict(counts), flush=True)
    report = dict(rank=rank, index=index, selected=profile, counts=counts)
    print(json.dumps(report), flush=True)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank", choices=("XI", "XII6", "XII7"))
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    ranks = (args.rank,) if args.rank else ("XI", "XII6", "XII7")
    for rank in ranks:
        profiles = tuple(root_profiles(rank))
        totals = Counter()
        for index in range(len(profiles)):
            totals.update(replay(rank, index, args.audit))
        actual = (
            len(profiles),
            totals["rooted cuts"],
            totals["completed"],
            totals["optimistic"],
        )
        if actual != EXPECTED[rank] or totals["refined"]:
            raise ValueError(f"Unexpected {rank} census: {actual}, {totals}")
        print(json.dumps(dict(rank=rank, totals=totals)), flush=True)


if __name__ == "__main__":
    main()
