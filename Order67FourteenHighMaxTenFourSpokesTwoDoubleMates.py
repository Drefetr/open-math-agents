"""Complete rooted high projection for the four-nonmark maximum with two doubles."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from typing import NamedTuple

from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67TerminalScreen import vertices
from order67_ten_eight_replay.projection import has_high_family


A, B = 8, 9
W = (1 << 10) - 1
UNATTACHED = (1 << 8) - 1
SELECTED = 15
A_DAUGHTERS = (1 << 10) | (1 << 11)
B_DAUGHTERS = (1 << 12) | (1 << 13)
MARKS = A_DAUGHTERS | B_DAUGHTERS
MAXIMUM = SELECTED | MARKS
MEMBERSHIPS = (0,) * 8 + (2, 2)
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
EXPECTED = {
    "cuts": 106, "geometries": 83668, "upper_leaves": 2291, "labels": 5217329,
    "local_marked": 152, "joint_marked": 5, "joint_all": 1, "coverage": 1,
}
EXPECTED_RESIDUE = ((48, 48, 192, 192, 3, 3, 12, 12, 0, 0), (7,) * 10)


class Option(NamedTuple):
    support: int
    chosen: tuple
    order: int
    retained: int
    slots: int
    need: int
    raw: int


def mask(items):
    return sum(1 << item for item in items)


def add_edge(graph, left, right):
    graph[left] |= 1 << right
    graph[right] |= 1 << left


def root_possible(graph, shortage):
    degrees = tuple(graph[v].bit_count() for v in range(4))
    # A chosen high of degree three spends either one deficit (c <= 6) or one T witness unit.
    charge = sum(1 if degree == 3 else max(0, degree - 3) for degree in degrees)
    return charge + shortage <= 2


def geometries(counts):
    profiles = tuple(range(16))
    relabelings = tuple(
        {label: mask(order[v] for v in vertices(label)) for label in profiles}
        for order in permutations(range(4))
    )
    for labels in combinations_with_replacement(profiles, 4):
        shortage = sum(max(0, 2 - label.bit_count()) for label in labels)
        if shortage > 2:
            continue
        base = [0] * 10
        for outside, label in enumerate(labels, 4):
            for vertex in vertices(label):
                add_edge(base, vertex, outside)
        if not root_possible(base, shortage):
            continue
        if any(tuple(sorted(relabel[label] for label in labels)) < labels for relabel in relabelings):
            continue
        counts["cuts"] += 1
        pairs = tuple((u, v) for u, v in combinations(range(4, 8), 2) if not base[u] & base[v])
        for choices in product((False, True), repeat=len(pairs)):
            inner = base.copy()
            for take, (u, v) in zip(choices, pairs, strict=True):
                if take:
                    if inner[u] & inner[v]:
                        break
                    add_edge(inner, u, v)
            else:
                mate_neighbors = tuple(sorted([0] + [1 << v for v in range(8)] + [
                    (1 << u) | (1 << v) for u, v in combinations(range(8), 2)
                    if not inner[u] & (1 << v)
                ]))
                for a_neighbors, b_neighbors in combinations_with_replacement(mate_neighbors, 2):
                    graph = inner.copy()
                    for v in vertices(a_neighbors):
                        add_edge(graph, v, A)
                    for v in vertices(b_neighbors):
                        add_edge(graph, v, B)
                    if root_possible(graph, shortage):
                        yield tuple(graph), shortage
                # A mate with the other mate as its only W neighbor would be T, which bars that edge.
                for u, v in combinations(range(8), 2):
                    graph = inner.copy()
                    add_edge(graph, A, B)
                    add_edge(graph, A, u)
                    add_edge(graph, B, v)
                    if root_possible(graph, shortage):
                        yield tuple(graph), shortage


def add_option(domain, graph, degrees, upper, selected, marks, source, order, retained, slots, floor, cap):
    chosen = tuple(vertices(selected))
    high_sum = sum(degrees[v] for v in chosen)
    low_sum = sum(upper[v] for v in chosen)
    if high_sum + low_sum < floor or 8 * len(chosen) - low_sum > cap:
        return
    marked_off = (MARKS ^ marks) & ~(1 << source)
    sigma_marks = sum(2 - (bool(selected & (1 << (A if v < 12 else B))))
                      for v in vertices(marked_off))
    off_crossings = (
        (graph[v] & selected).bit_count()
        + ((marks & A_DAUGHTERS).bit_count() if v == A else (marks & B_DAUGHTERS).bit_count() if v == B else 0)
        for v in vertices((W ^ selected) & ~(1 << source))
    )
    shortage = sigma_marks
    excess = 0
    for q in off_crossings:
        shortage += max(0, 2 - q)
        excess += max(0, q - 2)
    raw = floor + excess - high_sum
    need = max(raw, 8 * len(chosen) + shortage - cap)
    if low_sum >= need:
        domain.append(Option(selected | marks, chosen, order, retained, slots, need, raw))


def upper_options(graph, degrees, upper):
    leaves = {10: [], 12: []}
    supports = {3: [], 4: []}
    for width in (3, 4):
        for chosen in combinations(range(8), width):
            selected = mask(chosen)
            if any(graph[v] & selected for v in chosen):
                continue
            supports[width].append(selected)
            for source, rows in leaves.items():
                mate, marks = (A, B_DAUGHTERS) if source < 12 else (B, A_DAUGHTERS)
                if selected & graph[mate]:
                    continue
                attached_support = selected | (1 << mate)
                if width == 3:
                    for mark in vertices(marks):
                        add_option(rows, graph, degrees, upper, attached_support, 1 << mark,
                                   source, 11, 6, 2, 40, 8)
                    add_option(rows, graph, degrees, upper, attached_support, marks,
                               source, 12, 5, 3, 40, 5)
                    both = attached_support | (1 << (A + B - mate))
                    if not graph[A] & both and not graph[B] & both:
                        add_option(rows, graph, degrees, upper, both, 0, source, 11, 6, 2, 49, 8)
                else:
                    add_option(rows, graph, degrees, upper, attached_support, marks,
                               source, 12, 5, 3, 45, 6)
    if not all(leaves.values()):
        return leaves
    leaves[11] = leaves[10]
    leaves[13] = leaves[12]
    tens = {v: [] for v, (h, c) in enumerate(zip(degrees, upper, strict=True)) if (h, c) == (3, 7)}
    for width, candidates in supports.items():
        for selected in candidates:
            for source, rows in tens.items():
                if selected & (1 << source) or graph[source] & ~selected:
                    continue
                if width == 3:
                    add_option(rows, graph, degrees, upper, selected, MARKS, source, 12, 5, 2, 29, 6)
                else:
                    for omitted in range(10, 14):
                        add_option(rows, graph, degrees, upper, selected, MARKS ^ (1 << omitted),
                                   source, 12, 5, 2, 38, 6)
    return leaves | tens


def labels_for(graph, degrees, upper, shortage):
    domains = []
    for v, (h, c) in enumerate(zip(degrees, upper, strict=True)):
        if v >= A:
            domains.append((c,))
            continue
        minimum = max(0, 6 - h, 5 + shortage if v < 4 else 0)
        domains.append(tuple(low for low in range(minimum, c + 1)
                             if not (h == 3 and low == 7 and graph[v] & ((1 << A) | (1 << B)))))
    for label in product(*domains):
        allowance = 2 - shortage - sum(7 - label[v] for v in range(4))
        if allowance < 0:
            continue
        selected_tens = sum((h, c) == (3, 7) for h, c in zip(degrees[:4], label[:4], strict=True))
        if selected_tens <= allowance:
            yield label, allowance, selected_tens


def exact_options(upper_domains, degrees, label, allowance, selected_tens):
    grades = tuple(h + c for h, c in zip(degrees, label, strict=True))
    good = MARKS | mask(v for v, pair in enumerate(zip(grades, label, strict=True)) if pair in GOOD_TYPES)
    domains = {}
    for source, choices in upper_domains.items():
        if source < 10 and (degrees[source], label[source]) != (3, 7):
            continue
        viable = []
        for row in choices:
            chosen_sum = sum(label[v] for v in row.chosen)
            if chosen_sum < row.need:
                continue
            if MAXIMUM & (1 << source):
                overlap = (row.support & MAXIMUM & good).bit_count()
                if overlap > row.slots + allowance:
                    continue
                if selected_tens == 2 and source < 4 and overlap > 3:
                    continue
            viable.append((row.support, row.order, row.retained, chosen_sum - row.raw, row.slots))
        domains[source] = tuple(viable)
    return domains, good


def rank_filter(graph, lows):
    degrees = tuple(row.bit_count() + d for row, d in zip(graph, MEMBERSHIPS, strict=True))

    def allowed(source, row):
        width = (row.support & W).bit_count()
        total = row.support.bit_count()
        if source == -1:
            return row.support == MAXIMUM
        if source >= 10:
            return (row.order, total, width) in ((11, 5, 4), (11, 5, 5), (12, 6, 4), (12, 7, 5))
        if (degrees[source], lows[source]) == (3, 7):
            return (row.order, total) == (12, 7) and width in (3, 4)
        return True

    return allowed


def replay():
    counts = Counter()
    coverage_survivors = []
    for graph, shortage in geometries(counts):
        counts["geometries"] += 1
        if counts["geometries"] % 10000 == 0:
            print(dict(counts), flush=True)
        degrees = tuple(row.bit_count() + d for row, d in zip(graph, MEMBERSHIPS, strict=True))
        upper = tuple(min(7, 10 - h) for h in degrees)
        domains = upper_options(graph, degrees, upper)
        if not all(domains[source] for source in (10, 12)):
            continue
        counts["upper_leaves"] += 1
        for lows, allowance, selected_tens in labels_for(graph, degrees, upper, shortage):
            counts["labels"] += 1
            exact, good = exact_options(domains, degrees, lows, allowance, selected_tens)
            if not all(exact.values()):
                continue
            counts["local_marked"] += 1
            if not has_high_family(exact, good):
                continue
            counts["joint_marked"] += 1
            record = graph, MEMBERSHIPS, 0, 0, lows
            row_filter = rank_filter(graph, lows)
            if not overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)[0]:
                continue
            counts["joint_all"] += 1
            if overlap_search(record, coverage=True, row_filter=row_filter, low_good_types=GOOD_TYPES)[0]:
                counts["coverage"] += 1
                grade = max(9, *(h + c for h, c in zip(degrees, lows, strict=True)))
                if grade >= 10:
                    raise ValueError(f"Unexpected degree-ten survivor at {graph}, labels {lows}")
                coverage_survivors.append((graph, lows))
    if counts != EXPECTED or coverage_survivors != [EXPECTED_RESIDUE]:
        raise ValueError(f"Unexpected census {counts}, coverage survivors {coverage_survivors}")
    print("Rooted census", dict(counts), "sole coverage survivor has grade nine", flush=True)


if __name__ == "__main__":
    replay()
