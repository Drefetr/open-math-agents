"""Rooted cuts for four attached marks with four singleton mates."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement, islice, product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighMaxTenFourSpokesAttachedDoubleMate import (
    MARK_CHOICES, RANKS as ROWS, exact_geometry, support_shapes, top_geometry,
)
from Order67FourteenHighMaxTenFourSpokesOneIsolateDistinct import completions, cut_graphs
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from Order67TerminalScreen import vertices


SIZE = 10
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
MARKS = FULL ^ W
RANKS = ("xi4", "xi5", "xii6", "xii7w4", "xii7w5")
STAGES = ("root types", "labeled cuts", "cut classes", "completions", "rooted graphs",
          "initial maxima", "upper families", "local labels", "audits")
EXPECTED = {
    "xi4": (16, 14931, 529, 106713, 58476, 44069, 2, 2, 59),
    "xi5": (4, 6036, 38, 1144, 661, 536, 0, 0, 1),
    "xii6": (1, 740, 17, 4304, 1833, 1248, 0, 0, 2),
    "xii7w4": (235, 255700, 30842, 2675723, 1814402, 807142, 6, 7, 1815),
    "xii7w5": (64, 91862, 11837, 247995, 209437, 104120, 0, 0, 210),
}
EXPECTED_BASELINE = (235, 255700, 30842, 5624640, 3765629, 1949863, 6, 7, 3766)


def specs(rank):
    if rank == "xi4":
        for extra_mates in range(3):
            mates = (0, *range(1, 1 + extra_mates), 4, *range(5, 7 - extra_mates))
            selected_peer = SIZE + 1 + extra_mates
            for deficits in product(range(extra_mates + 1), repeat=4):
                total = sum(deficits)
                if total > extra_mates:
                    continue
                if tuple(sorted(deficits[1:1 + extra_mates])) != deficits[1:1 + extra_mates]:
                    continue
                if tuple(sorted(deficits[1 + extra_mates:])) != deficits[1 + extra_mates:]:
                    continue
                types = tuple((3 + d, 7 - d) for d in deficits)
                yield 11, mates, (selected_peer,), types, extra_mates - total, 0
    elif rank == "xi5":
        for grades in ((3, 3, 3, 3, 3), (2, 3, 3, 3, 3), (3, 2, 3, 3, 3), (3, 3, 3, 3, 2)):
            yield 11, (0, 1, 2, 3), (), tuple((h, 7) for h in grades), 0, sum(grades) - 14
    elif rank == "xii6":
        yield 12, (0, 1, 4, 5), (12, 13), ((3, 7),) * 4, 0, 0
    elif rank == "xii7w4":
        unattached_types = tuple((h, c) for c in (5, 6, 7) for h in range(max(0, 6 - c), 11 - c))
        for a in (kind for kind in unattached_types if kind[0]):
            for rest in combinations_with_replacement(unattached_types, 3):
                types = (a, *rest)
                deficit = sum(7 - c for _, c in types)
                grade = sum(h + c for h, c in types)
                if deficit <= 2 and grade >= 36:
                    yield 12, (0, 4, 5, 6), (11, 12, 13), types, 2 - deficit, grade - 36
    elif rank == "xii7w5":
        for first, second in product(range(1, 4), repeat=2):
            for rest in combinations_with_replacement(range(4), 3):
                grades = (first, second, *rest)
                if sum(grades) >= 10:
                    yield 12, (0, 1, 5, 6), (12, 13), tuple((h, 7) for h in grades), 0, sum(grades) - 10
    else:
        raise ValueError(rank)


def column_vectors(width, degrees, mark_crossings, left_sum, shortage, excess):
    groups = defaultdict(list)
    for i in range(width, SIZE):
        groups[degrees[i], mark_crossings[i]].append(i)
    group_values = tuple(
        tuple(combinations_with_replacement(range(max(crossing, 2 - shortage),
                                                  min(width + crossing, 2 + excess) + 1), len(indices)))
        for (_, crossing), indices in groups.items()
    )
    target = left_sum + sum(mark_crossings[width:])
    for values in product(*group_values):
        if sum(map(sum, values)) != target:
            continue
        if sum(max(0, 2 - q) for group in values for q in group) > shortage:
            continue
        if sum(max(0, q - 2) for group in values for q in group) > excess:
            continue
        right = [0] * (SIZE - width)
        for ((_, crossing), indices), chosen in zip(groups.items(), values, strict=True):
            for index, q in zip(indices, chosen, strict=True):
                right[index - width] = q - crossing
        yield tuple(right)


def cut_rows_possible(cut, daughters, types):
    """Require relaxed rows before choosing the omitted-side edges."""
    adjacency = explicit_adjacency(cut, daughters, 0)
    known = ((1 << len(types)) - 1) | MARKS
    grades = tuple(h + c for h, c in types) + (10,) * (SIZE - len(types))
    caps = tuple(c for _, c in types) + (7,) * (SIZE - len(types))
    t_sources = mask(i for i, hc in enumerate(types) if hc == (3, 7))
    outstanding = (MARKS ^ (1 << SIZE)) | t_sources
    for s, width, inside, _, barred in support_shapes(cut, adjacency):
        grade_w = sum(grades[i] for i in inside)
        deficit = width + sum(7 - caps[i] for i in inside)
        for k, order, floor, cap in ROWS.get(width, ()):
            grade = grade_w + 9 * k
            if deficit > cap or grade < floor:
                continue
            total = width + k
            t_rank = order == 12 and total == 7 and width in (3, 4)
            leaf_rank = width in (4, 5)
            sources = outstanding & ((t_sources if t_rank else 0) | (MARKS if leaf_rank else 0))
            if not sources:
                continue
            for marks in MARK_CHOICES[k]:
                if marks & barred:
                    continue
                support = s | marks
                possible = tuple(i for i in vertices(sources & outstanding & ~support) if not adjacency[i] & ~support)
                if not possible:
                    continue
                crossings = {i: (adjacency[i] & support).bit_count() for i in vertices(FULL ^ support)}
                excess = sum(max(0, q - 2) for q in crossings.values())
                shortage = sum(max(0, 2 - crossings[i]) for i in vertices(known & ~support))
                for i in possible:
                    center = crossings[i]
                    if (grade >= floor + excess - max(0, center - 2)
                            and deficit + shortage - max(0, 2 - center) <= cap):
                        outstanding ^= 1 << i
                if not outstanding:
                    return True
    return False


def geometries(rank, counts, *, accelerated=False):
    cut_keys = set()
    graph_keys = set()
    for order, mates, chosen_marks, types, shortage, excess in specs(rank):
        counts["root_types"] += 1
        width = len(types)
        daughters = tuple(int(i in mates) for i in range(SIZE))
        mark_crossings = tuple(int(i in mates and SIZE + mates.index(i) in chosen_marks)
                               for i in range(SIZE))
        left = tuple(h - daughters[i] for i, (h, _) in enumerate(types))
        lows = tuple(c for _, c in types)
        colors = tuple((i == 0, daughters[i], mark_crossings[i], lows[i] if i < width else 0)
                       for i in range(SIZE))
        for right in column_vectors(width, daughters, mark_crossings, sum(left), shortage, excess):
            for cut in cut_graphs(left, right):
                counts["cuts"] += 1
                key = canonical(cut, labels=colors)
                if key in cut_keys:
                    continue
                cut_keys.add(key)
                counts["cut_classes"] += 1
                if accelerated and not cut_rows_possible(cut, daughters, types):
                    counts["cut_row_exclusions"] += 1
                    continue
                for graph in completions(cut, width, -1):
                    counts["completions"] += 1
                    key = canonical(graph, labels=colors)
                    if key in graph_keys:
                        continue
                    graph_keys.add(key)
                    counts["geometry"] += 1
                    root = ((1 << width) - 1) | mask(chosen_marks)
                    adjacency = explicit_adjacency(graph, daughters, 0)
                    if adjacency[SIZE] & ~root or any(adjacency[i].bit_count() != h
                                                     for i, (h, _) in enumerate(types)):
                        raise ValueError((rank, graph, daughters, root, types))
                    yield graph, daughters, order, root, lows


def replay(rank, workers, accelerated):
    cuts, top, exact = Counter(), Counter(), Counter()
    cases = geometries(rank, cuts, accelerated=accelerated)
    seeds = []
    audited = 0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        while batch := tuple(islice(cases, 1000)):
            # Sample across the full ordering rather than just one root type.
            top_geometry(batch[0], audit=True)
            audited += 1
            for stats, record in pool.map(top_geometry, batch, chunksize=8):
                top.update(stats)
                if record:
                    seeds.append(record)
            if audited % 50 == 0:
                print(rank, top["geometry"], "rooted graphs", flush=True)
        for stats, joint in pool.map(exact_geometry, seeds, chunksize=2):
            exact.update(stats)
            if joint:
                raise ValueError(f"Unexpected joint terminal rows for {rank}: {joint}")

    observed = (
        *(cuts[key] for key in ("root_types", "cuts", "cut_classes", "completions", "geometry")),
        top["initial_maximum"], top["joint_top"], exact["local"], audited,
    )
    expected = EXPECTED_BASELINE if rank == "xii7w4" and not accelerated else EXPECTED[rank]
    if observed != expected:
        raise ValueError(f"Unexpected census for {rank}: {dict(zip(STAGES, observed, strict=True))}")
    print(rank, dict(zip(STAGES, observed, strict=True)), "zero joint", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank", choices=RANKS, help="run only one root rank")
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--baseline", action="store_true", help="complete all cuts before running the rank checks")
    args = parser.parse_args()
    ranks = (args.rank,) if args.rank else RANKS
    for rank in ranks:
        replay(rank, args.workers, accelerated=rank == "xii7w4" and not args.baseline)
