"""Replay six marks with exactly one bare pair and one isolate."""

from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighSixXSevenUsedGradeTen import mask, triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import compositions
from Order67TerminalScreen import independent_masks, vertices


FULL = (1 << 14) - 1
NONMARKS = (1 << 8) - 1
MARK_ROWS = tuple(
    (1 << paired) | mask(others)
    for paired in (11, 12)
    for others in combinations((8, 9, 10, 13), 3)
)
EXPECTED_T_GEOMETRIES = {4: 32123, 5: 9000, 6: 1565, 7: 147, 8: 0}
EXPECTED_WITHOUT_T = (18502, 10501, 0)


def center_possible(adjacency, caps, sources, source):
    old = adjacency[source]
    available = tuple(i for i in range(8) if i != source)
    for chosen in combinations(available, 3):
        if sum(i in sources for i in chosen) < 2:
            continue
        nonmarks = mask(chosen)
        if old & NONMARKS & ~nonmarks or any(adjacency[i] & nonmarks for i in chosen):
            continue
        grade = sum(adjacency[i].bit_count() + caps[i] for i in chosen)
        deficit = sum(8 - caps[i] for i in chosen)
        for marks in MARK_ROWS:
            raw_floor = 29 + (marks >> 13)
            if grade < raw_floor or any(adjacency[i] & marks for i in chosen):
                continue
            support = nonmarks | marks
            if old & ~support:
                continue
            crossings = [(adjacency[i] & support).bit_count()
                         for i in vertices(FULL ^ support) if i != source]
            if deficit + sum(max(0, 2 - c) for c in crossings) > 6:
                continue
            if grade >= raw_floor + sum(max(0, c - 2) for c in crossings):
                return True
    return False


def with_t_geometries(atlas, count, daughter_total=3):
    for graph in atlas:
        degrees = tuple(row.bit_count() for row in graph)
        eligible = tuple(i for i in range(8) if degrees[i] <= 3)
        for sources in combinations(eligible, count):
            daughters = [3 - h if i in sources else 0 for i, h in enumerate(degrees)]
            others = tuple(i for i in range(8) if i not in sources)
            remaining = daughter_total - sum(daughters)
            if remaining < 0 or remaining > 3 * len(others):
                continue
            for assignment in compositions(remaining, len(others)) if others else ((),):
                if any(d > 3 for d in assignment):
                    continue
                for i, d in zip(others, assignment, strict=True):
                    daughters[i] = d
                high = tuple(h + d for h, d in zip(degrees, daughters, strict=True))
                if max(high) > 10:
                    continue
                caps = [min(6 if h == 3 else 7, 10 - h) for h in high]
                for i in sources:
                    caps[i] = 7
                yield graph, tuple(daughters), sources, tuple(caps)


def replay_with_t(atlas):
    for count, expected in EXPECTED_T_GEOMETRIES.items():
        geometries = 0
        for graph, daughters, sources, caps in with_t_geometries(atlas, count):
            geometries += 1
            adjacency = explicit_adjacency(graph, daughters, 1) + (0,)
            if all(center_possible(adjacency, caps, sources, i) for i in sources):
                raise ValueError(f"Unexpected locally supported T geometry: {graph}, {daughters}, {sources}")
        if geometries != expected:
            raise ValueError(f"Unexpected geometry count for {count} T: {geometries}")
        print(f"{count} T, geometries: {geometries}, individually supported at every T: 0", flush=True)


def permits_cut(graph, lows, grades, support, chosen_mates, floor, cap, marked_shortage):
    selected = tuple(vertices(support))
    grade = sum(grades[i] for i in selected)
    deficit = sum(8 - lows[i] for i in selected)
    if grade < floor or deficit + marked_shortage > cap:
        return False
    crossings = tuple(
        (graph[i] & support).bit_count() + int(bool(chosen_mates & (1 << i)))
        for i in vertices(NONMARKS ^ support)
    )
    excess = sum(max(0, c - 2) for c in crossings)
    shortage = sum(max(0, 2 - c) for c in crossings)
    return grade >= floor + excess and deficit + shortage + marked_shortage <= cap


def replay_without_t(atlas):
    geometries = maxima = attached = 0
    for graph in atlas:
        degrees = tuple(row.bit_count() for row in graph)
        independent = tuple((s, s.bit_count()) for s in independent_masks(graph, NONMARKS))
        for mates in combinations(range(8), 3):
            mate_set = mask(mates)
            high = tuple(h + int(i in mates) for i, h in enumerate(degrees))
            lows = tuple(min(6 if h == 3 else 7, 10 - h) for h in high)
            grades = tuple(h + c for h, c in zip(high, lows, strict=True))
            if max(grades) < 10:
                continue
            geometries += 1
            if not any(
                (w >= 3 and not support & mate_set and permits_cut(
                    graph, lows, grades, support, mate_set, 11 + 5 * w, w + 3, 1))
                or (w >= 4 and (support & mate_set).bit_count() == 1 and permits_cut(
                    graph, lows, grades, support, mate_set & ~support, 15 + 5 * w, w + 2, 2))
                for support, w in independent
            ):
                continue
            maxima += 1
            candidates = tuple(s for s, w in independent if w == 3 and (s & mate_set).bit_count() == 1)
            if all(any(s & (1 << mate) and permits_cut(
                graph, lows, grades, s, mate_set & ~(1 << mate), 28, 6, 1)
                       for s in candidates) for mate in mates):
                attached += 1
    counts = (geometries, maxima, attached)
    if counts != EXPECTED_WITHOUT_T:
        raise ValueError(f"Unexpected no-T counts: {counts}")
    print("0 T, eligible geometries, maximum, all attached rows:", counts, flush=True)


def replay():
    atlas = triangle_free_atlas(8)
    if len(atlas) != 410:
        raise ValueError(f"Unexpected nonmark atlas size: {len(atlas)}")
    replay_with_t(atlas)
    replay_without_t(atlas)


if __name__ == "__main__":
    replay()
