"""Exclude grade-ten seven-spoke highs among seven attached marks."""

from itertools import combinations, product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import mask, triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import compositions
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


EXPECTED_COUNTS = {6: (836, 7, 0), 7: (14, 5, 3)}
EXPECTED_CAPPED = {
    3: (68759, 14, 0, 0, 0, 0),
    4: (17351, 9, 3, 240, 48, 0),
    5: (2578, 32, 3, 48, 21, 3),
}
EXPECTED_ONE = (113, 4, 0)
EXPECTED_TWO = (
    (64, 40, 48, 66, 68, 70, 57),
    (1, 2, 2, 1, 1, 0, 0),
    (3, 4),
    ((1, 6), (2, 6)),
)
EXPECTED_JOINT = {
    5: (
        ((0, 64, 24, 36, 68, 72, 50), (2, 1, 1, 1, 1, 1, 0)),
        ((2, 1, 24, 36, 68, 72, 48), (1, 1, 1, 1, 1, 1, 1)),
        ((4, 8, 17, 34, 68, 72, 48), (1, 1, 1, 1, 1, 1, 1)),
    ),
    7: (
        ((2, 65, 24, 36, 68, 72, 50), (2, 1, 1, 1, 1, 1, 0)),
        ((6, 9, 17, 34, 68, 72, 48), (1, 1, 1, 1, 1, 1, 1)),
        ((32, 64, 24, 36, 68, 73, 50), (2, 2, 1, 1, 1, 0, 0)),
    ),
}
NONMARKS = (1 << 7) - 1


def full_xii_options(adjacency, lows, source, widths, grade_floor):
    grades = tuple(a.bit_count() + c for a, c in zip(adjacency, lows, strict=True))
    old = adjacency[source]
    other_nonmarks = tuple(i for i in range(7) if i != source)
    for width in widths:
        for selected in combinations(other_nonmarks, width):
            nonmarks = mask(selected)
            if old & NONMARKS & ~nonmarks or any(adjacency[i] & nonmarks for i in selected):
                continue
            available = tuple(i for i in range(7, 14) if i != source and not adjacency[i] & nonmarks)
            for leaves in combinations(available, 7 - width):
                support = nonmarks | mask(leaves)
                if old & ~support:
                    continue
                crossings = tuple(
                    (neighbors & support).bit_count()
                    for i, neighbors in enumerate(adjacency)
                    if i != source and not support & (1 << i)
                )
                excess = sum(max(0, count - 2) for count in crossings)
                low_excess = sum(grades[i] for i in vertices(support)) - grade_floor - excess
                if low_excess < 0:
                    continue
                deficit = sum(8 - lows[i] for i in selected)
                shortage = sum(max(0, 2 - count) for count in crossings)
                if deficit + shortage <= 6:
                    yield support, low_excess


def joint_centers(domains, low_good):
    if not domains:
        return True
    source = min(domains, key=lambda i: len(domains[i]))
    for support in domains[source]:
        remaining = {
            i: tuple(
                other for other in choices
                if not (support & (1 << i) or other & (1 << source))
                or (support & other & low_good).bit_count() <= 2
            )
            for i, choices in domains.items() if i != source
        }
        if all(remaining.values()) and joint_centers(remaining, low_good):
            return True
    return False


def geometries(atlas, count):
    for graph in atlas:
        degrees = tuple(row.bit_count() for row in graph)
        for others in combinations(range(7), 7 - count):
            centers = tuple(i for i in range(7) if i not in others)
            daughters = [0 if i in others else 3 - degrees[i] for i in range(7)]
            remaining = 7 - sum(daughters)
            if min(daughters) < 0 or remaining < 0 or remaining > 3 * len(others):
                continue
            for assignment in compositions(remaining, len(others)) if others else ((),):
                if any(d > 3 for d in assignment):
                    continue
                lows = [(7,)] * 7
                for i, d in zip(others, assignment, strict=True):
                    daughters[i] = d
                    h = degrees[i] + d
                    cap = min(6 if h == 3 else 7, 10 - h)
                    lows[i] = tuple(range(max(0, 6 - h), cap + 1))
                if all(lows):
                    yield graph, tuple(daughters), centers, tuple(lows)


def center_screen(adjacency, label, centers, *, exact_types=False):
    lows = label + (8,) * 7
    domains = {
        i: tuple(support for support, _ in full_xii_options(adjacency, lows, i, (2, 3), 65))
        for i in centers
    }
    if not all(domains.values()):
        return False, False
    low_good = mask((*centers, *range(7, 14)))
    if exact_types:
        low_good |= mask(
            i for i, (neighbors, low) in enumerate(zip(adjacency, lows, strict=True))
            if (neighbors.bit_count(), low) in ((4, 6), (2, 7))
        )
    return True, joint_centers(domains, low_good)


def project(atlas, count):
    tested = local = 0
    joint = []
    for graph, daughters, centers, labels in geometries(atlas, count):
        adjacency = explicit_adjacency(graph, daughters, 0)
        for label in product(*labels):
            tested += 1
            is_local, is_joint = center_screen(adjacency, label, centers)
            local += is_local
            if is_joint:
                joint.append((graph, daughters, 0, 0, label))
    counts = (tested, local, len(joint))
    if counts != EXPECTED_COUNTS[count]:
        raise ValueError(f"Unexpected counts for {count} T: {counts}")
    print(f"{count} T, admissible, local, joint: {counts}", flush=True)
    return tuple(joint)


def project_capped(atlas, count):
    tested = top_local = top_joint = labels_tested = local = 0
    joint = []
    for graph, daughters, centers, labels in geometries(atlas, count):
        tested += 1
        adjacency = explicit_adjacency(graph, daughters, 0)
        is_local, is_joint = center_screen(adjacency, tuple(map(max, labels)), centers)
        top_local += is_local
        if not is_joint:
            continue
        top_joint += 1
        for label in product(*labels):
            labels_tested += 1
            is_local, is_joint = center_screen(adjacency, label, centers, exact_types=True)
            local += is_local
            if is_joint:
                joint.append((graph, daughters, 0, 0, label))
    counts = (tested, top_local, top_joint, labels_tested, local, len(joint))
    return counts, tuple(sorted(joint))


def project_two(atlas):
    tested = 0
    joint = []
    for graph in atlas:
        degrees = tuple(row.bit_count() for row in graph)
        sources = tuple(i for i, h in enumerate(degrees) if 1 <= h <= 2)
        for x, y in combinations(sources, 2):
            if graph[x] & (1 << y):
                continue
            available = tuple(i for i in range(7) if i not in (x, y))
            pairs = tuple(
                (a, b) for a, b in combinations(available, 2) if not graph[a] & (1 << b)
            )
            left = tuple((pair, mask(pair)) for pair in pairs if not graph[x] & ~mask(pair))
            right = tuple((pair, mask(pair)) for pair in pairs if not graph[y] & ~mask(pair))
            for (pair_x, support_x), (pair_y, support_y) in product(left, right):
                tested += 1
                daughters = [2 - (row & support_x).bit_count() for row in graph]
                daughters[x] = 3 - degrees[x]
                for i in pair_x:
                    daughters[i] = 4 - degrees[i]
                if min(daughters) < 0 or max(daughters) > 3 or sum(daughters) != 7:
                    continue
                if daughters[y] + degrees[y] != 3:
                    continue
                if any(sum(daughters[i] for i in pair) != 2 for pair in (pair_x, pair_y)):
                    continue
                if any(daughters[i] + degrees[i] != 4 for i in pair_y):
                    continue
                if any(
                    daughters[i] + (row & support_y).bit_count() != 2
                    for i, row in enumerate(graph) if i != y and i not in pair_y
                ):
                    continue
                joint.append((graph, tuple(daughters), (x, y), (pair_x, pair_y)))
    if tested != 2713 or joint != [EXPECTED_TWO]:
        raise ValueError(f"Unexpected exact two-T cuts: {tested}, {joint}")
    print("2 T, retained pair choices:", tested, "exact cuts:", joint, flush=True)
    graph, daughters, _, (pair_x, pair_y) = joint[0]
    adjacency = explicit_adjacency(graph, daughters, 0)
    mate, = set(pair_x) - set(pair_y)
    source = next(vertices(adjacency[mate] & ~NONMARKS))
    support_y = mask(pair_y)
    support_y |= mask(i for i in range(7, 14) if not adjacency[i] & support_y)
    low_good = mask(range(7, 14)) | (mask(pair_x) & mask(pair_y))
    if not support_y & (1 << source):
        raise ValueError("The second exact T row must choose the leaf source")
    for support in independent_masks(adjacency, (1 << 14) - 1):
        if support.bit_count() != 7 or (support & NONMARKS).bit_count() > 3:
            continue
        if support & (1 << mate) and (support & support_y & low_good).bit_count() <= 3:
            raise ValueError(f"Unexpected leaf support surviving exact overlap: {support}")
    print("2 T, supporting leaf XII rows: 0", flush=True)


def project_one(atlas):
    tested = local = 0
    joint = []
    for graph in atlas:
        degrees = tuple(row.bit_count() for row in graph)
        for source, degree in enumerate(degrees):
            if degree > 2:
                continue
            others = tuple(i for i in range(7) if i != source)
            for pair in combinations(others, 2):
                a, b = pair
                pair_mask = mask(pair)
                if graph[source] & ~pair_mask or graph[a] & (1 << b):
                    continue
                daughters = [2 - (row & pair_mask).bit_count() for row in graph]
                daughters[source] = 3 - degree
                for i in pair:
                    daughters[i] = 4 - degrees[i]
                if min(daughters) < 0 or max(daughters) > 3 or sum(daughters) != 7:
                    continue
                if sum(daughters[i] for i in pair) != 2:
                    continue
                high = tuple(h + d for h, d in zip(degrees, daughters, strict=True))
                top = [min(6 if h == 3 else 7, 10 - h) for h in high]
                top[source] = 7
                for i in pair:
                    top[i] = 6
                if any(h + c < 6 or c < 0 for h, c in zip(high, top, strict=True)):
                    continue
                tested += 1
                adjacency = explicit_adjacency(graph, daughters, 0)
                lows = tuple(top) + (8,) * 7
                leaves = mask(range(7, 14))
                good = leaves | pair_mask | (1 << source)
                chosen = pair_mask | mask(i for i in range(7, 14) if not adjacency[i] & pair_mask)
                domains = {source: ((chosen, 12, 5, 0, 2),)}
                for i in range(7, 14):
                    choices = []
                    for support, excess in full_xii_options(adjacency, lows, i, (1, 2, 3), 63):
                        common = (chosen & support & good).bit_count()
                        if chosen & (1 << i) and common > 3:
                            continue
                        if support & (1 << source) and common > 2 + excess:
                            continue
                        choices.append((support, 12, 5, excess, 3))
                    if not choices:
                        break
                    domains[i] = tuple(choices)
                if len(domains) != 8:
                    continue
                local += 1
                if has_high_family(domains, good):
                    joint.append((graph, tuple(daughters), source, pair, tuple(top)))
    counts = (tested, local, len(joint))
    if counts != EXPECTED_ONE:
        raise ValueError(f"Unexpected one-T results: {counts}, {joint}")
    print("1 T, exact cuts, local leaf rows, joint:", counts, flush=True)


def replay():
    atlas = triangle_free_atlas(7)
    if len(atlas) != 107:
        raise ValueError(f"Unexpected seven-vertex atlas size: {len(atlas)}")
    project_one(atlas)
    project_two(atlas)
    capped = {}
    for count in EXPECTED_CAPPED:
        counts, capped[count] = project_capped(atlas, count)
        if counts != EXPECTED_CAPPED[count]:
            raise ValueError(f"Unexpected counts for {count} T: {counts}")
        print(f"{count} T, geometries, top local, top joint, labels, local, joint:", counts, flush=True)
    project(atlas, 6)
    for count, joint in ((5, capped[5]), (7, project(atlas, 7))):
        if tuple(case[:2] for case in joint) != EXPECTED_JOINT[count] or any(case[4] != (7,) * 7 for case in joint):
            raise ValueError(f"Unexpected {count}-T profiles: {joint}")
        for index, case in enumerate(joint):
            coverage = count == 5 or index != 1
            accepted, required, counts = overlap_search(case, coverage=coverage)
            if accepted or (count == 7 and required != (56 if coverage else 0)):
                raise ValueError(f"Unexpected family result for {case[:2]}: {accepted}, {required}")
            print(f"excluded at {count} T:", case[:2], "required pairs:", required, counts, flush=True)


if __name__ == "__main__":
    replay()
