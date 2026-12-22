"""Replay the seven-mark case with one isolate and no (10,7) nonmark."""

from collections import Counter
from itertools import combinations, product

from Order67FourteenHighMaxTenElevenEightSpokes import (
    allowed_geometries,
    basic_options,
    explicit_adjacency,
    tight_domains,
)
from Order67FourteenHighMaxTenNineEightSpokes import family_case
from Order67FourteenHighMaxTenSixIsolates import HighProjection


EXPECTED_COUNTS = {"geometry": 11616, "leaf": 35, "base": 35, "root": 23, "labeled": 37}


def one_leaf_possible(graph, daughters, upper_lows, mate):
    """Test the full-XII ceilings at a daughter of the given mate."""
    available = [i for i in range(7) if i != mate]
    for width in (2, 3):
        for partners in combinations(available, width - 1):
            selected = (mate, *partners)
            support = sum(1 << i for i in selected)
            if any(graph[i] & support for i in selected):
                continue
            low_sum = sum(upper_lows[i] for i in selected)
            high_sum = sum(graph[i].bit_count() + daughters[i] for i in selected)
            selected_daughters = sum(daughters[i] for i in selected)
            others = tuple(i for i in range(7) if i not in selected)
            crosses = {i: daughters[i] + (graph[i] & support).bit_count() for i in others}
            for z in (0, 1):
                omissions = width + z - 1
                if selected_daughters > omissions:
                    continue
                if width == 3 and selected_daughters != omissions:
                    continue
                unrepresented = omissions - selected_daughters
                if unrepresented == 0:
                    choices = (None,)
                elif unrepresented == 1:
                    choices = tuple(i for i in others if daughters[i])
                else:
                    raise ValueError("Unexpected number of omitted peer leaves")
                for missing in choices:
                    mark_shortage = 2 * (1 - z) + omissions - 1 + unrepresented
                    crossings = tuple(crosses[i] - int(i == missing) for i in others)
                    excess = sum(max(0, crossing - 2) for crossing in crossings)
                    shortage = sum(max(0, 2 - crossing) for crossing in crossings)
                    if high_sum + low_sum + (7 - width) * 9 - z < 63 + excess:
                        continue
                    deficit = 8 * width - low_sum
                    if deficit + mark_shortage + shortage <= 6:
                        return True
    return False


def records_after_rank(geometry, caps, counts):
    graph, daughters, pairs, isolates, degrees = geometry
    adjacency = explicit_adjacency(graph, daughters, pairs)
    mark_lows = (8,) * 6
    shape = HighProjection(adjacency, 13, isolate_count=isolates, upper_lows=caps + mark_lows)
    representatives = tuple(7 + sum(daughters[:i]) for i, count in enumerate(daughters) if count)
    if basic_options(shape, shape.sums(caps + mark_lows), representatives) < 3:
        return
    counts["base"] += 1
    for root, (degree, low) in enumerate(zip(degrees, caps, strict=True)):
        if degree + low != 10:
            continue
        domains = tuple(
            (caps[i],) if i == root else tuple(range(max(0, 6 - h), caps[i] + 1))
            for i, h in enumerate(degrees)
        )
        domains = tight_domains(shape, domains, mark_lows, representatives)
        if not domains:
            continue
        counts["root"] += 1
        for label in product(*domains):
            sums = shape.sums(label + mark_lows)
            if basic_options(shape, sums, representatives) < 3:
                continue
            if any(
                h + c > 6 and not shape.possible(shape.patterns(i, c), sums)
                for i, (h, c) in enumerate(zip(degrees, label, strict=True))
            ):
                continue
            counts["labeled"] += 1
            yield graph, daughters, pairs, isolates, label


def replay():
    counts = Counter()
    local = set()
    for geometry in allowed_geometries(7):
        graph, daughters, pairs, isolates, degrees = geometry
        if pairs or isolates != 1 or max(daughters) > 2 or daughters.count(2) == 3:
            continue
        counts["geometry"] += 1
        caps = tuple(min(6 if h == 3 else 7, 10 - h) for h in degrees)
        if any(not one_leaf_possible(graph, daughters, caps, i)
               for i, count in enumerate(daughters) if count):
            continue
        counts["leaf"] += 1
        local.update(records_after_rank(geometry, caps, counts))
        HighProjection.patterns.cache_clear()

    if dict(counts) != EXPECTED_COUNTS or len(local) != 23:
        raise ValueError(f"Unexpected one-isolate rank census: {counts}, {len(local)} unique")
    print("one-isolate census:", dict(counts), "unique:", len(local), flush=True)
    joint = [row for row in sorted(local) if family_case((row, False))[1][0]]
    if joint:
        raise ValueError(f"Unexpected joint terminal projections: {joint}")
    print("joint terminal projections:", len(joint), flush=True)


if __name__ == "__main__":
    replay()
