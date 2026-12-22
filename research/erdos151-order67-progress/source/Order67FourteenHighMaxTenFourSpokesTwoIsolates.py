"""Replay four marks with two isolates and distinct daughter mates at order 67."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


SIZE = 10
CHOSEN = tuple(range(4))
SOURCE = 4
OTHER = tuple(range(5, SIZE))
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
ROOT_W = mask(CHOSEN)
MARKS = FULL ^ W
ISOLATES = (1 << 12) | (1 << 13)
DAUGHTERS = MARKS ^ ISOLATES
LEAVES = tuple(vertices(DAUGHTERS))
MARK_LOWS = (8,) * 4
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
MARK_CHOICES = {k: tuple(mask(group) for group in combinations(tuple(vertices(MARKS)), k))
                for k in (1, 2, 3, 4)}
RANKS = {4: ((1, 11, 49, 8), (3, 12, 63, 6)), 5: ((2, 12, 63, 6),)}


EXPECTED_CUTS = {'omit_isolate_cuts': 10581,
 'omit_isolate_cut_classes': 68,
 'omit_isolate_completions': 2129,
 'omit_isolate_geometry': 1294,
 'omit_daughter_cuts': 15380,
 'omit_daughter_cut_classes': 118,
 'omit_daughter_completions': 3714,
 'omit_daughter_geometry': 2224}
EXPECTED_TOP = {'geometry': 3518, 'initial_maximum': 3377, 'missing_fixed_t': 3373, 'no_top_family': 4}


def bipartite_cuts(left, right):
    graph = [0] * SIZE
    width = len(left)

    def visit(index, remaining):
        if index == width:
            if not any(remaining):
                yield tuple(graph)
            return
        after = width - index - 1
        must = tuple(j for j, n in enumerate(remaining) if n > after)
        can = tuple(j for j, n in enumerate(remaining) if 0 < n <= after)
        need = left[index] - len(must)
        if not 0 <= need <= len(can):
            return
        for extra in combinations(can, need):
            chosen = (*must, *extra)
            graph[index] = mask(width + j for j in chosen)
            for j in chosen:
                graph[width + j] |= 1 << index
            yield from visit(index + 1, tuple(n - (j in chosen) for j, n in enumerate(remaining)))
            for j in chosen:
                graph[width + j] ^= 1 << index
        graph[index] = 0

    yield from visit(0, right)


def completions(cut):
    graph = list(cut)
    possible = tuple((i, j) for i, j in combinations(OTHER, 2) if not cut[i] & cut[j])

    def visit(first):
        yield tuple(graph)
        for index in range(first, len(possible)):
            i, j = possible[index]
            if graph[i] & graph[j]:
                continue
            graph[i] |= 1 << j
            graph[j] |= 1 << i
            yield from visit(index + 1)
            graph[i] ^= 1 << j
            graph[j] ^= 1 << i

    yield from visit(0)


def cut_specs():
    """Daughter labels, chosen mark mask, fixed low labels, W left degrees and W right degrees."""
    for attached in ((4, 5), (5, 6)):
        daughters = tuple(int(i in attached) for i in range(SIZE))
        marks = (1 << 10) | (1 << 11) | (1 << 12)
        for high, change in (((2, 3, 3, 3), 0), ((3, 3, 3, 3), 1)):
            for exceptional in OTHER if change else (None,):
                right = (3 - daughters[SOURCE], *(2 + (i == exceptional) - daughters[i] for i in OTHER))
                yield daughters, marks, (7,) * 4, high, right, "omit_isolate", -1
    for omitted_mate, retained_mate in ((0, 4), (0, 5), (5, 4), (5, 6)):
        daughters = tuple(int(i in (omitted_mate, retained_mate)) for i in range(SIZE))
        retained_mark = 10 + int(retained_mate > omitted_mate)
        marks = ISOLATES | (1 << retained_mark)
        covered = omitted_mate in CHOSEN
        possibilities = ((None, -1), (0, 0), (1, 0)) if covered else ((None, 0),)
        for d_site, shortage in possibilities:
            lows = tuple(6 if i == d_site else 7 for i in CHOSEN)
            left = tuple(10 - c - daughters[i] for i, c in enumerate(lows))
            for exceptional in OTHER if shortage else (None,):
                right = (3 - (retained_mate == SOURCE),
                         *(2 + shortage * (i == exceptional) - (i == retained_mate) for i in OTHER))
                yield daughters, marks, lows, left, right, "omit_daughter", omitted_mate


def geometries(counts):
    cut_keys = set()
    graph_keys = set()
    for daughters, marks, lows, left, right, kind, omitted_mate in cut_specs():
        if min(right) < 0 or sum(left) != sum(right):
            raise ValueError((daughters, marks, lows, left, right))
        colors = tuple((daughters[i], i == SOURCE, i == omitted_mate, lows[i] if i < 4 else 0)
                       for i in range(SIZE))
        for cut in bipartite_cuts(left, right):
            counts[f"{kind}_cuts"] += 1
            key = kind, canonical(cut, labels=colors)
            if key in cut_keys:
                continue
            cut_keys.add(key)
            counts[f"{kind}_cut_classes"] += 1
            for graph in completions(cut):
                counts[f"{kind}_completions"] += 1
                key = kind, canonical(graph, labels=colors)
                if key in graph_keys:
                    continue
                graph_keys.add(key)
                counts[f"{kind}_geometry"] += 1
                yield graph, daughters, marks | ROOT_W, lows, kind


def support_shapes(graph, adjacency):
    for selected in independent_masks(graph, W):
        width = selected.bit_count()
        if width < 4:
            continue
        inside = tuple(vertices(selected))
        outside = tuple(vertices(W ^ selected))
        barred = 0
        for i in inside:
            barred |= adjacency[i] & DAUGHTERS
        yield selected, width, inside, outside, barred


def parameters(adjacency, degrees, caps, supports):
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    maxima = []
    terminals = []
    for s, width, inside, outside, barred in supports:
        deficit = sum(7 - caps[i] for i in inside)
        grade = sum(grades[i] for i in inside)
        if deficit <= 2:
            for k in (3, 4):
                room = 3 * k - 10 + barred.bit_count()
                if deficit > room:
                    continue
                for marks in MARK_CHOICES[k]:
                    if marks & barred or grade - 5 * width < 30 - 4 * k + (marks & ISOLATES).bit_count():
                        continue
                    support = s | marks
                    shortage = sum(max(0, 2 - (adjacency[i] & support).bit_count()) for i in outside)
                    if deficit + shortage <= room:
                        maxima.append((support, room - deficit - shortage))
        for k, order, floor, cap in RANKS.get(width, ()):
            if width + deficit > cap or grade + 9 * k < floor:
                continue
            for marks in MARK_CHOICES[k]:
                if marks & barred:
                    continue
                total_grade = grade + 9 * k - (marks & ISOLATES).bit_count()
                if total_grade < floor:
                    continue
                support = s | marks
                crossings = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
                excess = sum(max(0, q - 2) for q in crossings)
                shortage = sum(max(0, 2 - q) for q in crossings)
                terminals.append((support, order, total_grade, width + deficit + shortage, excess))
    return tuple(maxima), tuple(terminals)


def rows_at(adjacency, terminals, source, root, *, t=False):
    for support, order, grade, charge, excess in terminals:
        if support & (1 << source) or adjacency[source] & ~support:
            continue
        if t:
            if order != 12 or (support & W).bit_count() != 4 or charge > 6:
                continue
            if source == SOURCE and support != root:
                continue
            allowance, slots, lows = grade - 65 - (excess - 1), 2, 5
        else:
            if charge > (9 if order == 11 else 7):
                continue
            allowance = grade - (49 if order == 11 else 63) - excess
            slots, lows = (2, 6) if order == 11 else (3, 5)
        if allowance >= 0:
            yield support, order, lows, allowance, slots


def required_rank(source, high, low, order, support, root):
    width, total = (support & W).bit_count(), support.bit_count()
    if source in LEAVES:
        return (order, total, width) == (11, 5, 4) or (order, total) == (12, 7) and width in (4, 5)
    if source < SIZE and (high, low) == (3, 7):
        return (order, total, width) == (12, 7, 4) and (source != SOURCE or support == root)
    return True


class Projection(HighProjection):
    def __init__(self, adj, caps, maxima, root):
        self.maxima = frozenset(maxima)
        self.root = root
        super().__init__(adj, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in rows if row.support in self.maxima)
        if source is None:
            return rows
        return tuple(row for row in rows if required_rank(source, self.degrees[source], low, row.n,
                                                          row.support, self.root))


def audit_options(adjacency, degrees, caps, root, maxima, terminals):
    candidates = (s for s in independent_masks(adjacency, FULL) if (s & MARKS).bit_count() >= 3)
    shape = Projection(adjacency, caps, candidates, root)
    lows = caps + MARK_LOWS
    sums = shape.sums(lows)
    expected = {(r.support, r.low_excess) for r in rows_for(shape, -1, lows, sums)}
    if set(maxima) != expected:
        raise ValueError(("maximum", set(maxima) - expected, expected - set(maxima)))
    for source in (*LEAVES, *(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True)) if (h, c) == (3, 7))):
        expected = {(r.support, r.order, r.low_excess, r.slots) for r in rows_for(shape, source, lows, sums)}
        actual = {(s, n, excess, slots) for s, n, _, excess, slots in rows_at(adjacency, terminals, source, root,
                                                                           t=source < SIZE)}
        if actual != expected:
            raise ValueError(("terminal", source, actual - expected, expected - actual))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def top_geometry(case, *, audit=False):
    graph, daughters, root, fixed_lows, _ = case
    stats = Counter(geometry=1)
    adjacency = explicit_adjacency(graph, daughters, 0) + (0, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    fixed = {**dict(enumerate(fixed_lows)), SOURCE: 7}
    caps = tuple(fixed.get(i, min(7, 10 - h)) for i, h in enumerate(degrees))
    supports = tuple(support_shapes(graph, adjacency))
    first = True
    while True:
        maxima, terminals = parameters(adjacency, degrees, caps, supports)
        if audit:
            audit_options(adjacency, degrees, caps, root, maxima, terminals)
        if first:
            first = False
            if not maxima:
                return stats
            stats["initial_maximum"] += 1
        t_rows = {i: tuple(rows_at(adjacency, terminals, i, root, t=True))
                  for i, (h, c) in enumerate(zip(degrees, caps, strict=True)) if (h, c) == (3, 7)}
        if any(not t_rows[i] for i in t_rows if i in fixed):
            stats["missing_fixed_t"] += 1
            return stats
        # Losing a full XII in upper labels rules out c=7 at a degree-three source.
        drop = tuple(i for i, rows in t_rows.items() if not rows)
        if not drop:
            break
        caps = tuple(6 if i in drop else c for i, c in enumerate(caps))
    if not maxima:
        stats["lost_maximum"] += 1
        return stats
    leaves = {i: tuple(rows_at(adjacency, terminals, i, root)) for i in LEAVES}
    if not all(leaves.values()):
        stats["missing_leaf"] += 1
        return stats
    domains = {**leaves, **{i: rows for i, rows in t_rows.items() if i in fixed}}
    good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                        if (h + c, c) in GOOD_TYPES)
    retained = []
    for maximum, allowance in maxima:
        filtered = {i: tuple(row for row in rows if not maximum & (1 << i)
                             or (maximum & row[0] & good).bit_count() <= row[4] + allowance)
                    for i, rows in domains.items()}
        if has_high_family(filtered, good):
            retained.append(maximum)
    if not retained:
        stats["no_top_family"] += 1
        return stats
    raise ValueError(f"Unexpected upper family for {case}: {retained}")


def replay(workers):
    cuts = Counter()
    geometries_to_test = tuple(geometries(cuts))
    if cuts != EXPECTED_CUTS:
        raise ValueError(f"Unexpected rooted cut counts: {dict(cuts)}")
    print(f"Rooted cut census {dict(cuts)}", flush=True)
    sample = geometries_to_test[::max(1, len(geometries_to_test) // 24)]
    for case in sample:
        top_geometry(case, audit=True)
    print(f"Direct and inherited row sets agree on {len(sample)} sample geometries", flush=True)
    counts = Counter()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for index, stats in enumerate(pool.map(top_geometry, geometries_to_test, chunksize=6), 1):
            counts.update(stats)
            if index % 1000 == 0:
                print(f"Scanned {index} of {len(geometries_to_test)} rooted geometries", flush=True)
    if counts != EXPECTED_TOP:
        raise ValueError(f"Unexpected upper census: {dict(counts)}")
    print(f"Upper census {dict(counts)}, zero surviving geometries", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    replay(args.workers)
