"""Recompute the width-nine residues for two isolates at independence thirteen."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

O = range(5)
S = range(5, 12)
W = range(12)
J = (12, 13)
ALL_O = (1 << len(O)) - 1
MAXIMUM = sum(1 << v for v in (*S, *J))
FLOOR = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95}
O_PAIRS = tuple(combinations(O, 2))
TWO_CONTACT_MASKS = tuple(sorted((1 << a) | (1 << b) for a, b in O_PAIRS))
RENAMINGS = tuple(
    tuple(
        sum(1 << perm[v] for v in O if mask >> v & 1)
        for mask in range(1 << len(O))
    )
    for perm in permutations(O)
)
EXPECTED = {
    'crossing_rows': 2640,
    'canonical_crossings': 36,
    'bare_graphs': 1348,
    'optimistic_grade_ten': 1315,
    'optimistic_selected_R': 19,
    'exact_labels_selected_R': 19,
    'local_rows': 11,
    'simultaneous_rows': 9,
}


def crossing_rows():
    yield from combinations_with_replacement(TWO_CONTACT_MASKS, 7)
    for pairs in combinations_with_replacement(TWO_CONTACT_MASKS, 6):
        for v in O:
            yield tuple(sorted((*pairs, 1 << v)))


def canonical(rows):
    return all(rows <= tuple(sorted(rename[mask] for mask in rows)) for rename in RENAMINGS)


def extensions(rows):
    adjacency = [0] * len(W)
    for v, mask in zip(S, rows):
        adjacency[v] = mask
        for u in O:
            if mask >> u & 1:
                adjacency[u] |= 1 << v
    optional = tuple((u, v) for u, v in O_PAIRS if not (adjacency[u] & adjacency[v]))

    def visit(index):
        if index == len(optional):
            yield tuple(adjacency)
            return
        u, v = optional[index]
        yield from visit(index + 1)
        if adjacency[u] & adjacency[v]:
            return
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
        yield from visit(index + 1)
        adjacency[u] ^= 1 << v
        adjacency[v] ^= 1 << u

    yield from visit(0)


def support_geometry(adjacency):
    result = {}
    for size in range(len(W) + 1):
        options = []
        for chosen in combinations(W, size):
            mask = sum(1 << v for v in chosen)
            if any(adjacency[v] & mask for v in chosen):
                continue
            hits = tuple((adjacency[v] & mask).bit_count() for v in W)
            shortage = sum(max(0, 2 - hits[v]) for v in W if not (mask >> v & 1))
            excess = sum(max(0, hits[v] - 2) for v in W if not (mask >> v & 1))
            options.append((chosen, mask, shortage, excess))
        result[size] = options
    return result


def selected_r_rows(adjacency, options, high_degrees, lows, selected_r, mark):
    """Use the three proved terminal modes at a selected R."""
    allowed = []
    for n, width, isolates in ((10, 4, 0), (11, 6, 1), (11, 6, 2)):
        moves = n - 9
        retained_lows = 7 - moves
        for chosen, mask, shortage, excess in options[width - isolates]:
            if mask >> mark & 1 or adjacency[mark] & mask != adjacency[mark]:
                continue
            if (mask & selected_r).bit_count() + isolates > moves:
                continue
            deficit = sum(7 - lows[v] for v in chosen)
            if deficit + shortage > 5 * n + 24 - FLOOR[n] - retained_lows + 3 * isolates:
                continue
            raw = 5 * (n - width) + 8 * isolates + sum(high_degrees[v] + lows[v] for v in chosen)
            allowance = raw - FLOOR[n] - retained_lows - excess
            if allowance >= 0:
                allowed.append((n, isolates, mask, allowance))
    return tuple(allowed)


def terminal_rows(adjacency, options, high_degrees, lows, mark):
    """Relax an arbitrary marked enlargement using its retained old set."""
    is_j = mark in J
    if is_j:
        grade, old_high, old_low = 8, 0, 8
        neighbors = 0
    else:
        old_high, old_low = high_degrees[mark], lows[mark]
        grade = old_high + old_low
        neighbors = adjacency[mark]
    choices = set()
    for n in range(max(9, grade), 14):
        moves = n - grade
        for isolates in range(min(2 - is_j, 2 * moves) + 1):
            isolated_masks = tuple(
                sum(1 << v for v in chosen)
                for chosen in combinations(tuple(v for v in J if v != mark), isolates)
            )
            max_size = min(len(W), n - isolates, old_high + 2 * moves - isolates)
            for size in range(max_size + 1):
                width = size + isolates
                for chosen, mask, shortage_sum, excess_sum in options[size]:
                    if mask >> mark & 1:
                        continue
                    kept = (neighbors & mask).bit_count()
                    lost = old_high - kept
                    if lost > moves or width > old_high + 2 * moves - lost:
                        continue
                    shortage = shortage_sum - (0 if is_j else max(0, 2 - kept))
                    excess = excess_sum - max(0, kept - 2)
                    deficit = sum(7 - lows[v] for v in chosen)
                    raw = 5 * (n - width) + 8 * isolates + sum(high_degrees[v] + lows[v] for v in chosen)
                    min_retained = max(0, old_low - moves + lost)
                    max_retained = min(old_low, n - width)
                    for retained in range(min_retained, max_retained + 1):
                        if deficit + shortage > 5 * n + 24 + 2 * is_j - FLOOR[n] - retained + 3 * isolates:
                            continue
                        allowance = raw - FLOOR[n] - max(0, retained + kept - 2) - excess
                        if allowance < 0:
                            continue
                        # Losing an old low permits one shared low-good entrant
                        # for free. Any other move permits at most two.
                        gratis = 2 * moves - (old_low - retained)
                        for isolated_mask in isolated_masks:
                            choices.add((mask | isolated_mask, allowance, gratis))
    return tuple(sorted(choices))


def has_family(domains, low_good):
    def compatible(a, x, b, y):
        common = (x[0] & y[0] & low_good).bit_count()
        return (not (y[0] >> a & 1) or common <= x[2] + y[1]) and (
            not (x[0] >> b & 1) or common <= y[2] + x[1]
        )

    def search(active):
        if not active:
            return True
        mark = min(active, key=lambda m: len(active[m]))
        for x in active[mark]:
            next_active = {
                b: tuple(y for y in domain if compatible(mark, x, b, y))
                for b, domain in active.items()
                if b != mark
            }
            if all(next_active.values()) and search(next_active):
                return True
        return False

    return search(domains)


def check_labels(adjacency, options, high_degrees, max_lows, selected_r, counts):
    selected_marks = tuple(v for v in S if selected_r >> v & 1)

    def r_domains(lows):
        return tuple(
            selected_r_rows(adjacency, options, high_degrees, lows, selected_r, mark)
            for mark in selected_marks
        )

    if not all(r_domains(max_lows)):
        return
    counts['optimistic_selected_R'] += 1
    intervals = tuple(range(max(0, 6 - high_degrees[v]), max_lows[v] + 1) for v in O)
    for labels in product(*intervals):
        lows = (*labels, *(7,) * len(S))
        number_ten = sum(high_degrees[v] + lows[v] == 10 for v in O)
        if not number_ten:
            continue
        selected_options = r_domains(lows)
        if not all(selected_options):
            continue
        counts['exact_labels_selected_R'] += 1

        known = {(9, 7), (10, 6)}
        if number_ten == 1:
            known.add((9, 6))
        low_good = sum(1 << v for v in W if (high_degrees[v] + lows[v], lows[v]) in known) | sum(1 << v for v in J)
        domains = {}
        for mark in (*W, *J):
            if mark in W and high_degrees[mark] + lows[mark] < 7:
                continue
            domains[mark] = tuple(
                row for row in terminal_rows(adjacency, options, high_degrees, lows, mark)
                if not (MAXIMUM >> mark & 1)
                or (row[0] & MAXIMUM & low_good).bit_count() <= row[2]
            )
        if not all(domains.values()):
            continue
        counts['local_rows'] += 1
        if not has_family(domains, low_good):
            continue
        counts['simultaneous_rows'] += 1

        assert len(selected_marks) == len(S) and number_ten == 1
        assert all(not (adjacency[v] & ALL_O) for v in O)
        assert sorted((high_degrees[v] + lows[v], lows[v]) for v in O) == [
            (9, 6), (9, 6), (9, 7), (9, 7), (10, 6)
        ]
        assert all(options == ((11, 1, ALL_O, 0),) for options in selected_options)


def main():
    counts = Counter()
    for rows in crossing_rows():
        hits = tuple(sum(bool(mask & (1 << v)) for mask in rows) for v in O)
        if min(hits) < 2 or hits.count(2) > 2:
            continue
        counts['crossing_rows'] += 1
        if not canonical(rows):
            continue
        counts['canonical_crossings'] += 1
        selected_r = sum(1 << v for v, mask in zip(S, rows) if mask.bit_count() == 2)
        for adjacency in extensions(rows):
            counts['bare_graphs'] += 1
            high_degrees = tuple(mask.bit_count() for mask in adjacency)
            caps = tuple(min(6 if d == 3 else 7, 10 - d) for d in high_degrees[:5]) + (7,) * len(S)
            if max(high_degrees[v] + caps[v] for v in O) < 10:
                continue
            counts['optimistic_grade_ten'] += 1
            check_labels(adjacency, support_geometry(adjacency), high_degrees, caps, selected_r, counts)
    assert counts == EXPECTED, dict(counts)
    print(dict(counts))


if __name__ == '__main__':
    main()
