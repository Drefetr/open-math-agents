"""Two attached eight-spoke marks with a common mate at independence twelve.

The centered-XI cut census is followed by exact local labels, directed
overlap, and compulsory common-low coverage. The five surviving projections
are the input boundary for the separate final discard argument.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical

MARKS = (1 << 12) | (1 << 13)
ROOT = (1 << 5) - 1
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
EXPECTED = {
    0: {
        "labeled cuts": 6300,
        "rooted cuts": 8,
        "labeled completions": 5636,
        "T gate labeled": 886,
        "T gate rooted": 76,
        "refined geometries": 35,
        "local labels": 101,
        "partial deficit prunes": 4852,
        "directed labels": 8,
        "coverage labels": 5,
    },
    1: {
        "labeled cuts": 5460,
        "rooted cuts": 7,
        "labeled completions": 1502,
        "partial deficit prunes": 1022,
        "T gate labeled": 105,
        "T gate rooted": 23,
    },
    2: {
        "labeled cuts": 5040,
        "rooted cuts": 2,
        "labeled completions": 55,
        "partial deficit prunes": 15,
    },
    3: {
        "labeled cuts": 7455,
        "rooted cuts": 6,
        "labeled completions": 922,
        "partial deficit prunes": 653,
        "T gate labeled": 97,
        "T gate rooted": 9,
    },
    4: {
        "labeled cuts": 28500,
        "rooted cuts": 8,
        "labeled completions": 4671,
        "T gate labeled": 688,
        "T gate rooted": 49,
        "partial deficit prunes": 4573,
        "refined geometries": 10,
        "local labels": 17,
    },
    5: {
        "labeled cuts": 38220,
        "rooted cuts": 7,
        "labeled completions": 1163,
        "partial deficit prunes": 939,
        "T gate labeled": 27,
        "T gate rooted": 8,
    },
    6: {
        "labeled cuts": 93240,
        "rooted cuts": 5,
        "labeled completions": 900,
        "partial deficit prunes": 1072,
        "T gate labeled": 5,
        "T gate rooted": 2,
    },
    7: {
        "labeled cuts": 22200,
        "rooted cuts": 32,
        "labeled completions": 28559,
        "partial deficit prunes": 25892,
        "T gate labeled": 626,
        "T gate rooted": 193,
        "refined geometries": 32,
        "local labels": 39,
    },
    8: {
        "labeled cuts": 18960,
        "rooted cuts": 37,
        "labeled completions": 11628,
        "partial deficit prunes": 7456,
        "T gate labeled": 109,
        "T gate rooted": 57,
    },
    9: {
        "labeled cuts": 17220,
        "rooted cuts": 9,
        "labeled completions": 461,
        "partial deficit prunes": 189,
    },
    10: {
        "labeled cuts": 25725,
        "rooted cuts": 12,
        "labeled completions": 1408,
        "partial deficit prunes": 818,
        "T gate labeled": 19,
        "T gate rooted": 5,
    },
    11: {
        "labeled cuts": 28500,
        "rooted cuts": 20,
        "labeled completions": 9413,
        "partial deficit prunes": 8690,
        "T gate labeled": 62,
        "T gate rooted": 25,
    },
    12: {
        "labeled cuts": 38220,
        "rooted cuts": 16,
        "labeled completions": 2911,
        "partial deficit prunes": 2141,
        "T gate labeled": 31,
        "T gate rooted": 14,
    },
    13: {
        "labeled cuts": 38220,
        "rooted cuts": 7,
        "labeled completions": 1143,
        "partial deficit prunes": 981,
        "T gate labeled": 13,
        "T gate rooted": 5,
    },
    14: {
        "labeled cuts": 50232,
        "rooted cuts": 47,
        "labeled completions": 15602,
        "partial deficit prunes": 17261,
        "T gate labeled": 757,
        "T gate rooted": 140,
        "refined geometries": 45,
        "local labels": 82,
    },
    15: {
        "labeled cuts": 58230,
        "rooted cuts": 69,
        "labeled completions": 8654,
        "partial deficit prunes": 6922,
        "T gate labeled": 116,
        "T gate rooted": 64,
    },
    16: {
        "labeled cuts": 19440,
        "rooted cuts": 17,
        "labeled completions": 444,
        "partial deficit prunes": 244,
        "T gate labeled": 6,
        "T gate rooted": 3,
    },
    17: {
        "labeled cuts": 29295,
        "rooted cuts": 37,
        "labeled completions": 2455,
        "partial deficit prunes": 1711,
        "T gate labeled": 26,
        "T gate rooted": 14,
    },
    18: {
        "labeled cuts": 46620,
        "rooted cuts": 27,
        "labeled completions": 12775,
        "partial deficit prunes": 12763,
        "T gate labeled": 230,
        "T gate rooted": 67,
    },
    19: {
        "labeled cuts": 62160,
        "rooted cuts": 21,
        "labeled completions": 4275,
        "partial deficit prunes": 2985,
        "T gate labeled": 93,
        "T gate rooted": 30,
    },
    20: {
        "labeled cuts": 93240,
        "rooted cuts": 11,
        "labeled completions": 2433,
        "partial deficit prunes": 2537,
        "T gate labeled": 7,
        "T gate rooted": 3,
    },
    21: {
        "labeled cuts": 144180,
        "rooted cuts": 43,
        "labeled completions": 5891,
        "partial deficit prunes": 7615,
        "T gate labeled": 71,
        "T gate rooted": 25,
        "refined geometries": 7,
        "local labels": 7,
    },
    22: {
        "labeled cuts": 73080,
        "rooted cuts": 44,
        "labeled completions": 2661,
        "partial deficit prunes": 2561,
        "T gate labeled": 36,
        "T gate rooted": 14,
    },
    23: {
        "labeled cuts": 93240,
        "rooted cuts": 11,
        "labeled completions": 1642,
        "partial deficit prunes": 1791,
    },
    24: {
        "labeled cuts": 111000,
        "rooted cuts": 20,
        "labeled completions": 656,
        "partial deficit prunes": 824,
    },
}


def profiles():
    types = tuple(product((9, 10), range(3)))
    for a in types:
        for tail in combinations_with_replacement(types, 4):
            chosen = (a, *tail)
            if sum(b for b, _ in chosen) in (49, 50) and sum(d for _, d in chosen) <= 2:
                yield chosen


def columns(profile):
    grade = sum(b for b, _ in profile)
    delta = sum(d for _, d in profile)
    for q in combinations_with_replacement(range(4), 7):
        if sum(q) != grade - 37 + delta:
            continue
        shortage = sum(max(0, 2 - v) for v in q)
        excess = sum(max(0, v - 2) for v in q)
        if shortage <= 2 - delta and excess <= grade - 49:
            yield q


def independent(mask, graph):
    return all(not graph[i] & mask for i in range(12) if mask >> i & 1)


class Profile:
    def __init__(self, values):
        self.values = values
        self.rows = tuple(
            b - 7 + d - (2 if i == 0 else 0) for i, (b, d) in enumerate(values)
        )
        self.labels = (
            tuple((int(i == 0), 1, *values[i]) for i in range(5)) + ((0, 0, 0, 0),) * 7
        )
        self.pinned = tuple(i for i, x in enumerate(values) if x == (10, 0))
        assert len(self.pinned) >= 2
        groups = defaultdict(list)
        for i in range(1, 5):
            groups[values[i]].append(i)
        maps = []
        for pp in product(*(permutations(group) for group in groups.values())):
            m = list(range(5))
            for group, images in zip(groups.values(), pp):
                for old, new in zip(group, images):
                    m[old] = new
            maps.append(tuple(m))
        self.maps = tuple(maps)

    def key(self, cut):
        """Fix A, permute equal selected types, and sort the omitted columns."""
        columns = tuple(cut[i] & 31 for i in range(5, 12))
        return min(
            tuple(
                sorted(
                    sum(1 << p[i] for i in range(5) if col >> i & 1) for col in columns
                )
            )
            for p in self.maps
        )

    def caps(self, graph):
        caps = [7 - d for _, d in self.values]
        for i in range(5, 12):
            h = graph[i].bit_count()
            upper = min(7, 10 - h)
            if h == 3 and graph[i] & 1:
                upper = min(upper, 6)
            caps.append(upper)
        return tuple(caps)

    def options(self, cut):
        """Precompute bare-independent T supports retaining old W neighbors."""
        result = {}
        for x in self.pinned:
            old = cut[x]
            eligible = tuple(i for i in range(1, 12) if i != x)
            result[x] = tuple(
                mask
                for choice in combinations(eligible, 5)
                if not old & ~(mask := sum(1 << i for i in choice))
                and independent(mask, cut)
            )
        return result

    def prune(self, graph):
        """Later edges cannot restore the retained-neighbor deficit budget."""
        c = self.caps(graph)
        return min(c) < 0 or any(
            sum(7 - c[i] for i in range(12) if graph[x] >> i & 1) > 1
            for x in self.pinned
        )

    def finish(self, cut, count):
        """Adjoin every triangle-free omitted-side edge set not pruned above."""
        graph = list(cut)
        pairs = tuple(
            (i, j) for i, j in combinations(range(5, 12), 2) if not graph[i] & graph[j]
        )

        def rec(start):
            if self.prune(graph):
                count["partial deficit prunes"] += 1
                return
            yield tuple(graph)
            for k in range(start, len(pairs)):
                u, v = pairs[k]
                if (
                    graph[u] & graph[v]
                    or graph[u].bit_count() >= 10
                    or graph[v].bit_count() >= 10
                ):
                    continue
                graph[u] |= 1 << v
                graph[v] |= 1 << u
                yield from rec(k + 1)
                graph[u] ^= 1 << v
                graph[v] ^= 1 << u

        yield from rec(0)

    def gate(self, graph, choices):
        """Test optimistic five-W T rows with both marks and XII budgets."""
        caps = self.caps(graph)
        if min(caps) < 0:
            return False
        grade = tuple(
            graph[i].bit_count() + (2 if i == 0 else 0) + caps[i] for i in range(12)
        )
        for x, options in choices.items():
            if sum(7 - caps[i] for i in range(12) if graph[x] >> i & 1) > 1:
                return False
            for support in options:
                if not independent(support, graph):
                    continue
                chosen = [i for i in range(12) if support >> i & 1]
                delta = sum(7 - caps[i] for i in chosen)
                if delta > 1:
                    continue
                q = [
                    (graph[v] & support).bit_count() + (2 if v == 0 else 0)
                    for v in range(12)
                    if v != x and not support >> v & 1
                ]
                if delta + sum(max(0, 2 - z) for z in q) <= 1 and sum(
                    grade[i] for i in chosen
                ) >= 47 + sum(max(0, z - 2) for z in q):
                    break
            else:
                return False
        return True


def keep(source, high_degree, low, order, support):
    if source == 12:
        return order == 11 and support == ROOT
    if source == 13:
        return order == 11 and support.bit_count() == 5
    if source >= 0 and (high_degree, low) == (3, 7):
        return order == 12 and support.bit_count() == 7 and support & MARKS == MARKS
    return True


class Projection(HighProjection):
    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source is None:
            return options
        degree = self.degrees[source] if source >= 0 else 0
        return tuple(
            row for row in options if keep(source, degree, low, row.n, row.support)
        )


def refine(graph, profile, count, fingerprints):
    daughters = (2,) + (0,) * 11
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:12])
    caps = tuple(
        7 - profile[i][1] if i < 5 else min(6 if h == 3 and graph[i] & 1 else 7, 10 - h)
        for i, h in enumerate(degrees)
    )
    ranges = tuple(
        (caps[i],) if i < 5 else tuple(range(max(0, 6 - h), caps[i] + 1))
        for i, h in enumerate(degrees)
    )
    shape = Projection(adjacency, 12, isolate_count=0, upper_lows=caps + (8, 8))
    domains = tight_domains(shape, ranges, (8, 8), (12, 13))
    if domains:
        count["refined geometries"] += 1
        for label in supported_labels(shape, degrees, domains, (12, 13)):
            count["local labels"] += 1
            lows = label + (8, 8)
            record = graph, daughters, 0, 0, label

            def row_filter(i, row):
                return keep(
                    i,
                    shape.degrees[i] if i >= 0 else 0,
                    lows[i] if i >= 0 else 0,
                    row.order,
                    row.support,
                )

            if overlap_search(
                record,
                independence=12,
                row_filter=row_filter,
                low_good_types=GOOD_TYPES,
            )[0]:
                count["directed labels"] += 1
                covered, _, _ = overlap_search(
                    record,
                    independence=12,
                    coverage=True,
                    row_filter=row_filter,
                    low_good_types=GOOD_TYPES,
                )
                if covered:
                    count["coverage labels"] += 1
                    fingerprints.add((graph, label))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay(profile_index):
    profile = Profile(tuple(profiles())[profile_index])
    cuts, survivors, fingerprints = set(), set(), set()
    count = Counter()
    for q in columns(profile.values):
        for cut in bipartite_cuts(profile.rows, q):
            count["labeled cuts"] += 1
            key = profile.key(cut)
            if key in cuts:
                continue
            cuts.add(key)
            count["rooted cuts"] += 1
            choices = profile.options(cut)
            if any(not options for options in choices.values()):
                count["empty cut supports"] += 1
                continue
            for graph in profile.finish(cut, count):
                count["labeled completions"] += 1
                if not profile.gate(graph, choices):
                    continue
                count["T gate labeled"] += 1
                key = canonical(graph, labels=profile.labels)
                if key in survivors:
                    continue
                survivors.add(key)
                count["T gate rooted"] += 1
                refine(graph, profile.values, count, fingerprints)
    return dict(count), fingerprints


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--record-counts", type=Path, help="write census counts to this explicit path"
    )
    args = parser.parse_args()
    observed = {}
    fingerprints = set()
    for index in range(len(tuple(profiles()))):
        count, residue = replay(index)
        observed[index] = count
        fingerprints.update(residue)
        print(json.dumps({"profile": index, "counts": count}), flush=True)
        if count != EXPECTED[index]:
            raise ValueError(f"Unexpected profile {index}: {count}")
    if args.record_counts:
        args.record_counts.write_text(json.dumps(observed, indent=2), encoding="utf-8")
    from Order67FourteenHighMaxTenTwoSpokesTwelveCommonMateDiscard import FINGERPRINTS

    if fingerprints != FINGERPRINTS:
        raise ValueError(f"Unexpected discard boundary: {fingerprints ^ FINGERPRINTS}")
    print(
        f"All 25 profiles checked; {len(fingerprints)} discard fingerprints match.",
        flush=True,
    )


if __name__ == "__main__":
    main()
