"""Replay the width-seven maximum with four marks, one pair and one common mate."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

from Order67TerminalScreen import vertices


MATE = 9
NONMARKS = (1 << 10) - 1
EXPECTED = {
    "cuts": 14,
    "geometries": 2662,
    "labels": 71662,
    "daughter": 664,
    "local": 0,
}


def mask(items):
    return sum(1 << item for item in items)


def add_edge(adjacency, left, right):
    adjacency[left] |= 1 << right
    adjacency[right] |= 1 << left


def geometries(counts):
    """Root W positions 0 through 3 in the exact maximum."""
    profiles = tuple(label for label in range(16) if label.bit_count() >= 2)
    relabelings = tuple(
        {label: mask(order[i] for i in vertices(label)) for label in profiles}
        for order in permutations(range(4))
    )
    for labels in combinations_with_replacement(profiles, 5):
        base = [0] * 10
        for outside, label in enumerate(labels, 4):
            for chosen in vertices(label):
                add_edge(base, chosen, outside)
        if any(neighbors.bit_count() > 3 for neighbors in base[:4]):
            continue
        if any(tuple(sorted(relabel[label] for label in labels)) < labels for relabel in relabelings):
            continue
        counts["cuts"] += 1

        possible_edges = tuple(
            (left, right) for left, right in combinations(range(4, MATE), 2)
            if not base[left] & base[right]
        )
        for include in product((False, True), repeat=len(possible_edges)):
            adjacency = base.copy()
            for take, (left, right) in zip(include, possible_edges, strict=True):
                if take:
                    add_edge(adjacency, left, right)
            # A selected neighbor of the mate cannot become a seven-spoke ten.
            candidates = tuple(v for v in range(MATE) if v >= 4 or adjacency[v].bit_count() < 2)
            for size in (1, 2, 3):
                for neighbors in combinations(candidates, size):
                    neighbor_set = mask(neighbors)
                    if any(adjacency[v] & neighbor_set for v in neighbors):
                        continue
                    graph = adjacency.copy()
                    for v in neighbors:
                        add_edge(graph, MATE, v)
                    yield tuple(graph)


def labels_for(graph, degrees):
    retained_at_t = 0
    for v in range(4):
        if degrees[v] == 3:
            retained_at_t |= graph[v]
    domains = [(7,)] * 4
    for v in range(4, MATE):
        high = degrees[v]
        minimum = max(0, 6 - high, 6 if retained_at_t & (1 << v) else 0)
        domains.append(tuple(
            low for low in range(minimum, min(7, 10 - high) + 1)
            if not (high == 3 and low == 7 and graph[MATE] & (1 << v))
        ))
    domains.append((10 - degrees[MATE],))
    return product(*domains)


def supports(graph):
    for chosen in combinations(range(10), 4):
        selected = mask(chosen)
        if any(graph[v] & selected for v in chosen):
            continue
        crossings = tuple((v, (graph[v] & selected).bit_count())
                          for v in vertices(NONMARKS ^ selected))
        yield selected, chosen, crossings


def daughter_supports(options, degrees):
    """Both daughters have the same necessary XI supports on W."""
    return tuple(
        selected for selected, chosen, crossings in options
        if selected & (1 << MATE)
        and all(q <= 2 for _, q in crossings)
        and all(degrees[v] >= 3 for v in chosen)
        and sum(degrees[v] - 3 for v in chosen) + sum(2 - q for _, q in crossings) <= 2
    )


def local_ranks(graph, options, degrees, lows, grades):
    """Test the symmetric paired-leaf rank and every grade-ten seven-spoke rank."""
    tens = mask(v for v, (high, low) in enumerate(zip(degrees, lows, strict=True))
                if (high, low) == (3, 7))
    paired_leaf = False
    admitted_tens = 0
    for selected, chosen, crossings in options:
        grade = sum(grades[v] for v in chosen)
        extra = sum(7 - lows[v] for v in chosen)

        # At a paired XI only the old paired mark is chosen. Both daughters are omitted.
        if grade == 40 and all(q <= 2 for _, q in crossings):
            daughter_shortage = 2 if selected & (1 << MATE) else 4
            shortage = sum(2 - q for _, q in crossings)
            if 4 + extra + shortage + daughter_shortage <= 8:
                paired_leaf = True

        if selected & (1 << MATE):
            continue
        # All remaining rows choose both daughters, giving their omitted mate two crossings.
        full_crossings = tuple((v, q + (2 if v == MATE else 0)) for v, q in crossings)
        shortage = sum(max(0, 2 - q) for _, q in full_crossings)
        excess = sum(max(0, q - 2) for _, q in full_crossings)
        if 4 + extra + shortage <= 6 and grade - excess >= 36:
            paired_leaf = True

        if grade < 38 or extra > 1:
            continue
        for source, crossings_at_source in full_crossings:
            source_bit = 1 << source
            if not tens & source_bit or graph[source] & ~selected:
                continue
            off_shortage = shortage - max(0, 2 - crossings_at_source)
            off_excess = excess - max(0, crossings_at_source - 2)
            if extra + off_shortage <= 1 and grade - off_excess >= 38:
                admitted_tens |= source_bit

    return paired_leaf and admitted_tens == tens


def replay():
    counts = Counter({name: 0 for name in EXPECTED})
    for graph in geometries(counts):
        counts["geometries"] += 1
        degrees = tuple(row.bit_count() + (2 if v == MATE else 0) for v, row in enumerate(graph))
        options = tuple(supports(graph))
        daughters = daughter_supports(options, degrees)
        for lows in labels_for(graph, degrees):
            counts["labels"] += 1
            if not daughters:
                continue
            grades = tuple(high + low for high, low in zip(degrees, lows, strict=True))
            grade_tens = mask(v for v, grade in enumerate(grades) if grade == 10)
            if not any(selected & grade_tens == selected for selected in daughters):
                continue
            counts["daughter"] += 1
            counts["local"] += local_ranks(graph, options, degrees, lows, grades)
    counts = dict(counts)
    if counts != EXPECTED:
        raise AssertionError((counts, EXPECTED))
    print(counts)


if __name__ == "__main__":
    replay()
