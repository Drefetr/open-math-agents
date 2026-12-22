"""Replay a rooted XI for a triple mate among five attached eight-spoke leaves."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts, finish_cuts
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


SIZE = 9
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
MARKS = FULL ^ W
LEAVES = tuple(range(SIZE, 14))
TRIPLE = (9, 10, 11)
ROOT_W = 15
ROOT_SOURCE = TRIPLE[0]
MARK_LOWS = (8,) * 5
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
MARK_CHOICES = {k: tuple(mask(group) for group in combinations(LEAVES, k))
                for k in (1, 3, 4, 5)}
RANKS = {2: ((12, 5),), 3: ((12, 4),), 4: ((11, 1), (12, 3))}
PROFILES = (
    ("32", (3, 0, 0, 0, 2, 0, 0, 0, 0), None, None),
    ("311_C_omitted", (3, 0, 0, 0, 1, 1, 0, 0, 0), None, None),
    ("311_C_chosen_short_B", (3, 1, 0, 0, 1, 0, 0, 0, 0), None, 4),
    ("311_C_chosen_short_unattached", (3, 1, 0, 0, 1, 0, 0, 0, 0), None, 5),
    ("311_C_chosen_D_A", (3, 1, 0, 0, 1, 0, 0, 0, 0), 0, None),
    ("311_C_chosen_D_C", (3, 1, 0, 0, 1, 0, 0, 0, 0), 1, None),
    ("311_C_chosen_D_unattached", (3, 1, 0, 0, 1, 0, 0, 0, 0), 2, None),
)
PROFILE_STAGES = ("labeled_cuts", "rooted_cuts", "labeled_graphs", "rooted_graphs", "top_maximum_roots",
                  "top_leaf", "top_T", "top_family", "top_family_roots")
EXPECTED_PROFILES = {
    "32": (36, 1, 4, 3, 49, 0, 0, 0, 0),
    "311_C_omitted": (36, 2, 8, 7, 55, 7, 0, 0, 0),
    "311_C_chosen_short_B": (12, 1, 16, 9, 96, 9, 0, 0, 0),
    "311_C_chosen_short_unattached": (31, 5, 120, 62, 437, 57, 2, 1, 6),
    "311_C_chosen_D_A": (136, 6, 136, 71, 527, 64, 0, 0, 0),
    "311_C_chosen_D_C": (36, 2, 8, 6, 59, 6, 0, 0, 0),
    "311_C_chosen_D_unattached": (22, 3, 14, 9, 88, 8, 0, 0, 0),
}
EXPECTED_TOTAL = {
    "labeled_cuts": 309, "rooted_cuts": 20, "labeled_graphs": 306, "rooted_graphs": 167,
    "top_maximum": 167, "top_maximum_roots": 1311, "top_leaf": 151, "top_T": 2,
    "top_family": 1, "top_family_roots": 6, "exact_geometry": 1, "exact_roots": 6,
}
EXPECTED_AUDIT = {"graphs": 167, "maximum_rows": 1311, "terminal_rows": 2420}


def rooted_geometries(daughters, grade_six_spokes, short, counts):
    chosen = tuple(3 + (i == grade_six_spokes) - daughters[i] for i in range(4))
    omitted = tuple(2 - (i == 4) - (i == short) for i in range(4, 9))
    if sum(chosen) != sum(omitted):
        raise ValueError(f"Inconsistent rooted degrees {chosen}, {omitted}")
    colors = tuple((d, i < 4, i == 4, i == grade_six_spokes, i == short)
                   for i, d in enumerate(daughters))
    cut_keys = set()
    graph_keys = set()
    for cut in bipartite_cuts(chosen, omitted):
        counts["labeled_cuts"] += 1
        key = canonical(cut, labels=colors)
        if key in cut_keys:
            continue
        cut_keys.add(key)
        counts["rooted_cuts"] += 1
        for graph in finish_cuts(cut):
            counts["labeled_graphs"] += 1
            key = canonical(graph, labels=colors)
            if key not in graph_keys:
                graph_keys.add(key)
                counts["rooted_graphs"] += 1
                yield graph


def maximum_options(adjacency, selected, chosen_daughters, deficit):
    width = (selected & W).bit_count()
    if width < 2:
        return
    for k in (4, 5):
        if (k == 4 and width < 3) or deficit > 3 * k - 12 + chosen_daughters.bit_count():
            continue
        for marks in MARK_CHOICES[k]:
            if marks & chosen_daughters:
                continue
            support = selected | marks
            shortage = sum(max(0, 2 - (adjacency[i] & support).bit_count())
                           for i in vertices(W ^ selected))
            allowance = 3 * k - 12 + chosen_daughters.bit_count() - deficit - shortage
            if allowance >= 0:
                yield support, allowance


def support_parameters(graph, daughters, caps):
    adjacency = explicit_adjacency(graph, daughters, 0)
    grades = tuple(adjacency[i].bit_count() + c for i, c in enumerate(caps))
    maxima = []
    cuts = []
    for selected in independent_masks(graph, W):
        chosen = tuple(vertices(selected))
        width = len(chosen)
        if width < 2:
            continue
        chosen_daughters = 0
        for i in chosen:
            chosen_daughters |= adjacency[i] & MARKS
        grade = sum(grades[i] for i in chosen)
        deficit = sum(7 - caps[i] for i in chosen)
        maxima.extend(maximum_options(adjacency, selected, chosen_daughters, deficit))
        for order, k in RANKS.get(width, ()):
            high_grade = grade + 9 * k
            floor, cap = (49, 8) if order == 11 else (63, 6)
            if high_grade < floor or width + deficit > cap:
                continue
            for marks in MARK_CHOICES[k]:
                if marks & chosen_daughters:
                    continue
                support = selected | marks
                crossing = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
                shortage = sum(max(0, 2 - q) for q in crossing)
                excess = sum(max(0, q - 2) for q in crossing)
                cuts.append((support, order, high_grade, width + deficit + shortage, excess))
    return adjacency, tuple(maxima), cuts


def rank_allowed(source, high, low, order, support, rooted_xi):
    width = (support & W).bit_count()
    if source == ROOT_SOURCE:
        return order == 11 and support == rooted_xi
    if source in TRIPLE:
        return (order, support.bit_count(), width) == (11, 5, 4)
    if source in LEAVES:
        return (order, support.bit_count(), width) == (11, 5, 4) or (
            (order, support.bit_count()) == (12, 7) and width in (3, 4)
        )
    if source < SIZE and (high, low) == (3, 7):
        return (order, support.bit_count()) == (12, 7) and width in (2, 3, 4)
    return True


def top_domains(adjacency, cuts, forced_t, rooted_xi):
    domains = {}
    for source in (*LEAVES, *forced_t):
        high = adjacency[source].bit_count()
        low = 7 if source in forced_t else 8
        rows = []
        for support, order, grade, charge, excess in cuts:
            if support & (1 << source) or adjacency[source] & ~support:
                continue
            if not rank_allowed(source, high, low, order, support, rooted_xi):
                continue
            floor, cap, slots = ((65, 6, 2) if source in forced_t else
                                 (49, 8, 2) if order == 11 else (63, 6, 3))
            if charge - max(0, 2 - high) > cap:
                continue
            allowance = grade - floor - excess + max(0, high - 2)
            if allowance >= 0:
                rows.append((support, order, 5 if order == 12 else 6, allowance, slots))
        domains[source] = tuple(rows)
    return domains


def audit_top(adjacency, caps, maxima, domains, rooted_xi, counts):
    lows = caps + MARK_LOWS
    shape = HighProjection(adjacency, 13, isolate_count=0, upper_lows=lows)
    sums = shape.sums(lows)
    generic_maxima = {row.support: row.low_excess for row in rows_for(shape, -1, lows, sums)
                      if (row.support & MARKS).bit_count() >= 4}
    if dict(maxima) != generic_maxima:
        raise ValueError(f"Maximum row disagreement at {adjacency}")
    counts["graphs"] += 1
    counts["maximum_rows"] += len(generic_maxima)
    for source, rows in domains.items():
        generic_rows = {
            (row.support, row.order, row.low_excess, row.slots)
            for row in rows_for(shape, source, lows, sums)
            if rank_allowed(source, adjacency[source].bit_count(), lows[source], row.order, row.support, rooted_xi)
        }
        if {(s, n, allowance, slots) for s, n, _, allowance, slots in rows} != generic_rows:
            raise ValueError(f"Terminal row disagreement at {adjacency}, source {source}")
        counts["terminal_rows"] += len(generic_rows)
    HighProjection.patterns.cache_clear()


def top_check(graph, daughters, rooted_xi, counts, audit):
    degrees = tuple(row.bit_count() + d for row, d in zip(graph, daughters, strict=True))
    caps = tuple(min(7, 10 - h) for h in degrees)
    if any(degrees[i] + caps[i] != 10 for i in range(4)):
        raise ValueError("Rooted XI does not choose four grade tens")
    forced_t = tuple(i for i in range(4) if (degrees[i], caps[i]) == (3, 7))
    adjacency, maxima, cuts = support_parameters(graph, daughters, caps)
    domains = top_domains(adjacency, cuts, forced_t, rooted_xi)
    if audit is not None:
        audit_top(adjacency, caps, maxima, domains, rooted_xi, audit)
    if not maxima:
        return ()
    counts["top_maximum"] += 1
    counts["top_maximum_roots"] += len(maxima)
    if not all(domains[i] for i in LEAVES):
        return ()
    counts["top_leaf"] += 1
    if not all(domains.values()):
        return ()
    counts["top_T"] += 1
    good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                        if (h + c, c) in GOOD_TYPES)
    surviving = []
    for maximum, allowance in maxima:
        restricted = {
            i: tuple(row for row in rows if not maximum & (1 << i)
                     or (maximum & row[0] & good).bit_count() <= allowance + row[4])
            for i, rows in domains.items()
        }
        if has_high_family(restricted, good):
            surviving.append(maximum)
    if surviving:
        counts["top_family"] += 1
        counts["top_family_roots"] += len(surviving)
    return tuple(surviving)


class Projection(HighProjection):
    def __init__(self, adjacency, caps, rooted_xi, maxima):
        self.rooted_xi = rooted_xi
        self.maxima = frozenset(maxima)
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in rows if row.support in self.maxima)
        if source is None:
            return rows
        return tuple(row for row in rows if rank_allowed(source, self.degrees[source], low, row.n,
                                                         row.support, self.rooted_xi))


def exact_check(graph, daughters, rooted_xi, maxima, counts):
    counts["exact_geometry"] += 1
    counts["exact_roots"] += len(maxima)
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    # This projection fixes the XI and restricts the maximum to the surviving roots.
    shape = Projection(adjacency, caps, rooted_xi, maxima)
    # The four nonmarks of the exact XI have forced grade ten.
    domains = tuple((caps[i],) if i < 4 else tuple(range(max(0, 6 - h), caps[i] + 1))
                    for i, h in enumerate(degrees))
    refined = tight_domains(shape, domains, MARK_LOWS, LEAVES)
    if refined:
        raise ValueError(f"Unexpected exact label domains at {graph}, {daughters}, {rooted_xi}, {maxima}")
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay(audit):
    total = Counter()
    audit_counts = Counter() if audit else None
    for name, daughters, grade_six_spokes, short in PROFILES:
        counts = Counter()
        rooted_xi = ROOT_W | (1 << (SIZE + sum(daughters[:4])))
        for graph in rooted_geometries(daughters, grade_six_spokes, short, counts):
            maxima = top_check(graph, daughters, rooted_xi, counts, audit_counts)
            if maxima:
                exact_check(graph, daughters, rooted_xi, maxima, counts)
        if tuple(counts[stage] for stage in PROFILE_STAGES) != EXPECTED_PROFILES[name]:
            raise ValueError(f"Unexpected profile counts for {name}: {counts}")
        print(name, dict(counts), flush=True)
        total.update(counts)
    if total != EXPECTED_TOTAL:
        raise ValueError(f"Unexpected replay counts {total}")
    print(f"Total counts {dict(total)}, zero refined domains", flush=True)
    if audit_counts is not None:
        if audit_counts != EXPECTED_AUDIT:
            raise ValueError(f"Unexpected generic projection row counts {audit_counts}")
        print(f"Generic projection row audit {dict(audit_counts)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="compare all upper rows with the generic projection")
    replay(parser.parse_args().audit)
