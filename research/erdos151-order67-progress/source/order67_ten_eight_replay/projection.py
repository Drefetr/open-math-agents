"""High and common-low projections for the fourteen-high ten-eight-spoke case."""

from collections import Counter
from itertools import product

from Order67FourteenHighThirteenDegreeNineManyEight import (
    bits,
    canonical,
    complement_graphs,
    compositions,
    independent_masks,
    labeled_graph,
    members,
    options,
    support_rows,
)
from Order67TerminalScreen import ALL, FLOOR


H = tuple(range(14))
MARKS = tuple(range(4, 14))
MARK_MASK = bits(MARKS)
C4 = ((0, 2), (0, 3), (1, 2), (1, 3))
ISOLATE_LANES = (
    (4, 2, (12, 12, 12, 12)),
    (3, 3, (12, 12, 12, 12)),
    (4, 3, (12, 12, 12)),
    (4, 4, (12, 12)),
    (4, 4, (12, 13)),
    (4, 4, (13, 13)),
)


def _leaf_shapes():
    shapes = set()
    for neighbors in complement_graphs(4):
        for pairs in range(6):
            for total in range(11 - 2 * pairs):
                if total == pairs == 0:
                    continue
                for attachments in compositions(total, 4):
                    if any(len(row) + count > 9 for row, count in zip(neighbors, attachments)):
                        continue
                    isolates = 10 - 2 * pairs - total
                    shape = canonical(neighbors, attachments, pairs, isolates, (0,) * 4)[:4]
                    shapes.add(shape)
    for core, attachments, pairs, isolates in sorted(shapes):
        neighbors = [set() for _ in attachments]
        for u, v in core:
            neighbors[u].add(v)
            neighbors[v].add(u)
        yield neighbors, attachments, pairs, isolates


def leaf_census(shapes):
    """Expand allowed low-degree labels and keep the necessary high projections."""
    counts = Counter()
    residues = set()
    for neighbors, attachments, pairs, isolates in shapes:
        counts["shapes"] += 1
        high = tuple(len(row) + count for row, count in zip(neighbors, attachments))
        domains = tuple(range(max(0, 6 - h), min(7, 9 - h) + 1) for h in high)
        if not all(domains):
            continue
        rows = tuple(support_rows(neighbors, attachments, pairs, isolates))
        # Increasing c raises the bare grade and lowers the selected deficit.
        low_max = tuple(max(domain) for domain in domains)
        grade_max = tuple(c + h for c, h in zip(low_max, high))
        if not all(options(rows, low_max, grade_max, pairs, attachments)):
            continue
        counts["optimistic"] += 1
        for low in product(*domains):
            counts["labels"] += 1
            grades = tuple(c + h for c, h in zip(low, high))
            if all(options(rows, low, grades, pairs, attachments)):
                counts["survivors"] += 1
                residues.add(canonical(neighbors, attachments, pairs, isolates, low))
    return dict(counts), sorted(residues)


def support_parameters(neigh, c, *, sizes=range(14)):
    """Yield the selected support, counts, deficits and bare high crossings."""
    grades = tuple(c[v] + row.bit_count() for v, row in enumerate(neigh))
    for support in independent_masks(neigh, sizes):
        t = support.bit_count()
        grade = sum(grades[v] for v in members(support))
        deficit = sum(8 - c[v] for v in members(support))
        cut = {v: (neigh[v] & support).bit_count() for v in members(ALL ^ support)}
        excess = sum(max(0, degree - 2) for degree in cut.values())
        shortage = sum(max(0, 2 - degree) for degree in cut.values())
        saturated = bits(v for v, degree in cut.items() if degree >= 2)
        yield support, t, grade, deficit, cut, excess, shortage, saturated


def maximum_options(parameters, order):
    """Yield supports and low excess allowances at the requested maximum order."""
    floor = FLOOR[order]
    for support, t, grade, deficit, _, excess, shortage, _ in parameters:
        slack = 5 * (order - t) + grade - floor - excess
        if t <= order and slack >= 0 and deficit + shortage <= 5 * order + 28 + t - floor:
            yield support, slack


def necessary_options(residue, *, orders=(11, 12, 13)):
    """Return the labeled graph and necessary terminal options at each mark."""
    neigh, c, _, _ = labeled_graph(residue)
    high = tuple(row.bit_count() for row in neigh)
    marks = range(len(residue[1]), len(H))
    assert all(c[v] == 8 and high[v] <= 1 for v in marks)
    domains = {v: [] for v in marks}
    for support, t, grade, deficit, cut, excess, shortage, _ in support_parameters(
        neigh, c, sizes=range(6, 11)
    ):
        for mark, kept in cut.items():
            if mark not in domains or kept != high[mark]:
                continue
            if kept:
                slots = ((12, 5),) if t == 7 else ((13, 4),) if t == 9 else ()
            else:
                slots = (
                    (n, r)
                    for n in orders
                    if t <= 2 * (n - 8)
                    for r in range(16 - n, min(8, n - t) + 1)
                )
            for n, retained in slots:
                if n not in orders:
                    continue
                centered = retained + kept - 2
                raw = 5 * (n - t) + grade - FLOOR[n] - centered - excess
                off_shortage = shortage - (2 - kept)
                cap = 5 * n + 28 + t - retained - FLOOR[n] - deficit - off_shortage
                allowance = min(raw, cap)
                if allowance >= 0:
                    moves = n - (8 + kept)
                    overlap_bound = 2 * moves - (8 - retained)
                    domains[mark].append((support, n, retained, allowance, overlap_bound))
    return neigh, c, domains


def append_possible(parameters, neigh, c, v, *, high, maximum_order=13):
    """Check whether an initial ordinary append can pass a terminal bound."""
    old_high = neigh[v].bit_count()
    grade_v = old_high + c[v]
    for _, t, grade, deficit, cut, excess, shortage, _ in parameters:
        if v not in cut:
            continue
        kept = cut[v]
        lost = old_high - kept
        off_excess = excess - max(0, kept - 2)
        off_shortage = shortage - max(0, 2 - kept)
        for n in range(max(9, grade_v + 1, t), maximum_order + 1):
            moves = n - grade_v - 1
            if lost > moves or t > old_high + int(high) + 2 * moves - lost:
                continue
            retained = max(0, c[v] - moves + lost)
            if t + retained > n:
                continue
            centered = max(0, kept + retained - 2)
            raw = 5 * (n - t) + grade - centered - off_excess
            cap = 5 * n + 28 + t - retained - deficit - off_shortage
            if raw >= FLOOR[n] and cap >= FLOOR[n]:
                return True
    return False


def _family_index(domains):
    variants = []
    index = {}
    for mark, choices in domains.items():
        index[mark] = bits(range(len(variants), len(variants) + len(choices)))
        variants.extend((mark, *choice) for choice in choices)
    return variants, index


def _compatible_masks(variants, low_good):
    compatible = []
    for mark, support, _, _, allowance, common in variants:
        admitted = []
        for i, (peer, other, _, _, other_allowance, other_common) in enumerate(variants):
            if mark == peer:
                continue
            overlap = (support & other & low_good).bit_count()
            if support & (1 << peer) and overlap > allowance + other_common:
                continue
            if other & (1 << mark) and overlap > other_allowance + common:
                continue
            admitted.append(i)
        compatible.append(bits(admitted))
    return compatible


def has_high_family(domains, low_good):
    variants, index = _family_index(domains)
    if not all(index.values()):
        return False
    compatible = _compatible_masks(variants, low_good)

    def visit(remaining):
        if not remaining:
            return True
        mark = min(remaining, key=lambda v: remaining[v].bit_count())
        for candidate in members(remaining[mark]):
            rest = {v: rows & compatible[candidate] for v, rows in remaining.items() if v != mark}
            if all(rest.values()) and visit(rest):
                return True
        return False

    return visit(index)


def known_good(neigh, c, parameters, marks, *, high, maximum_order=13):
    """Return highs certified to have only bare edges into the requested part."""
    return bits(
        v for v in H
        if (v in marks and (not high or neigh[v])) or
        (c[v] + neigh[v].bit_count() >= 7 and
         not append_possible(parameters, neigh, c, v, high=high, maximum_order=maximum_order))
    )


def has_low_cover(residue, *, orders=(11, 12, 13), maximum_order=13):
    orders = tuple(n for n in orders if n <= maximum_order)
    neigh, c, domains = necessary_options(residue, orders=orders)
    variants, index = _family_index(domains)
    if not all(index.values()):
        return False
    parameters = tuple(support_parameters(neigh, c, sizes=range(maximum_order + 1)))
    grade = tuple(c[v] + neigh[v].bit_count() for v in H)
    low_good = known_good(neigh, c, parameters, domains, high=False, maximum_order=maximum_order)
    high_good = known_good(neigh, c, parameters, domains, high=True, maximum_order=maximum_order)
    lows = tuple(independent_masks(neigh, range(2, 6)))
    low_rows = tuple(bits(i for i, low in enumerate(lows) if low & (1 << v)) for v in H)
    required = set()
    for v in domains:
        for w in members(low_good & ~(1 << v)):
            if neigh[v] & (1 << w) or neigh[v] & neigh[w]:
                continue
            if neigh[v] and not (high_good & (1 << w) or neigh[v] & high_good):
                continue
            if not neigh[v] and not high_good & (1 << v):
                continue
            required.add((min(v, w), max(v, w)))
    needed = tuple(low_rows[v] & low_rows[w] for v, w in sorted(required))

    allowed_lows = []
    for mark, support, n, _, allowance, _ in variants:
        old_high = neigh[mark].bit_count()
        exact = support.bit_count() == old_high + 2 * (n - grade[mark])
        all_good = not (support & ~neigh[mark] & ~low_good)
        saturated = bits(
            v for v in members((ALL ^ support) & ~(1 << mark))
            if (neigh[v] & support).bit_count() >= 2
        )
        admitted = []
        for i, low in enumerate(lows):
            hits = (low & support).bit_count()
            if hits > 2 + allowance:
                continue
            if exact and all_good and low & (1 << mark):
                if hits == 1 or (hits == 0 and (low & saturated).bit_count() > allowance):
                    continue
            admitted.append(i)
        allowed_lows.append(bits(admitted))

    maximums = {bits(i for i, low in enumerate(lows) if (low & support).bit_count() <= 2 + slack)
                for support, slack in maximum_options(parameters, maximum_order)}
    compatible = _compatible_masks(variants, low_good)

    def visit(remaining, possible):
        if not remaining:
            return any(all(row & maximum & possible for row in needed) for maximum in maximums)
        mark = min(remaining, key=lambda v: remaining[v].bit_count())
        for candidate in members(remaining[mark]):
            allowed = possible & allowed_lows[candidate]
            if not all(row & allowed for row in needed):
                continue
            rest = {v: rows & compatible[candidate] for v, rows in remaining.items() if v != mark}
            if all(rest.values()) and visit(rest, allowed):
                return True
        return False

    return visit(index, (1 << len(lows)) - 1)


def leaf_cases():
    """Recompute and check the six leaf-bearing residues using their census IDs."""
    census, residues = leaf_census(_leaf_shapes())
    if census != {"shapes": 3873, "optimistic": 32, "labels": 7808, "survivors": 83} or len(residues) != 62:
        raise ValueError(f'Unexpected ten-mark leaf census: {census}, {len(residues)} residues')
    joint = {}
    for i, residue in enumerate(residues):
        _, _, domains = necessary_options(residue)
        if has_high_family(domains, bits(domains)):
            joint[i] = residue
    assert len(joint) == 19, tuple(joint)
    cases = {i: residue for i, residue in joint.items() if has_low_cover(residue)}
    assert tuple(cases) == (12, 26, 27, 44, 48, 57), tuple(cases)
    return cases


def isolate_case():
    """Check the mixed and all-grade-nine C4 projections left by the reductions."""
    base = (C4, (0, 0, 0, 0), 0, 10)
    mixed = (*base, (7, 7, 6, 7))
    all_nine = (*base, (7, 7, 7, 7))
    assert not has_low_cover(mixed), mixed
    assert has_low_cover(all_nine), all_nine
    return all_nine


def isolate_filters(first, second, orders):
    """Return the marked and maximum support filters for one C4 lane."""
    first_group = tuple(range(4, 4 + first))
    second_group = tuple(range(4 + first, 4 + first + second))
    other = tuple(range(4 + first + second, 14))
    assert len(other) == len(orders)
    first_mask, second_mask = bits(first_group), bits(second_group)
    first_side = first_mask | second_mask
    opposite = dict.fromkeys(first_group, second_mask)
    opposite.update(dict.fromkeys(second_group, first_mask))
    other_orders = dict(zip(other, orders, strict=True))

    def domain(v, option):
        support, n, _, _, _ = option
        if v in other_orders:
            return n == other_orders[v] and support & 15 == 12 and not support & MARK_MASK & ~first_side
        return n == 12 and support & 15 == 3 and support & first_side == opposite[v]

    def maximum(support):
        return bool(support & 12) and not support & 3

    return domain, maximum
