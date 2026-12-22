"""Replay the narrow-terminal exclusions in the five-X, no-Y, no-V case."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json

from Order67FourteenHighFourXNoY import completions
from Order67TerminalScreen import Projection, RESIDUAL, SIZE, independent_masks, vertices


X = tuple(range(5))
X_MASK = (1 << len(X)) - 1
ALL_HIGH = tuple(range(SIZE))
HIGH_PAIRS = tuple(combinations(ALL_HIGH, 2))

# Each pair gives high bare degree and low bare degree.
TYPES = {
    "A": (3, 7), "C": (5, 6), "D": (4, 6), "R": (2, 7),
    "S": (3, 6), "P": (6, 5), "Q": (5, 5),
}
PROFILES = {
    3: ("AAA", "AAC", "AAD", "ACR"),
    4: ("AA", "AC", "AD", "CR", "CC", "CD", "CS", "DD", "AP", "RP", "AQ"),
}
EXPECTED = {2: (79, 1727, 2759), 3: (228, 137537, 330), 4: (66, 33640, 239)}
THREE_NARROW = {
    "22233": ((316, 7906049, 206935, 203707), {312: 203664, 313: 16, 314: 1, 315: 26}),
    "22234": ((158, 2345594, 4520, 2398), {156: 1836, 157: 562}),
    "22244": ((26, 294158, 3808, 0), {}),
}
COMMON_NARROW = (24, 24, 24, 7, 7)


def mask_of(indices):
    return sum(1 << vertex for vertex in indices)


def x_support_patterns(width):
    yield from support_patterns((2, 2, 2, 2, width))


def support_patterns(widths):
    options = [tuple(combinations((v for v in X if v != i), size))
               for i, size in enumerate(widths)]
    renamings = tuple(p for p in permutations(X) if all(widths[i] == widths[p[i]] for i in X))
    for rows in product(*options):
        masks = tuple(map(mask_of, rows))
        for rename in renamings:
            transformed = [0] * len(X)
            for i, row in enumerate(rows):
                transformed[rename[i]] = mask_of(rename[v] for v in row)
            if tuple(transformed) < masks:
                break
        else:
            yield masks


@lru_cache(maxsize=None)
def membership_multisets(first, targets, slots):
    """Sorted nonzero column masks of at most the given number of vertices."""
    if not any(targets):
        return ((),)
    if not slots:
        return ()
    result = []
    for mask in range(first, 1 << len(targets)):
        remaining = tuple(n - ((mask >> i) & 1) for i, n in enumerate(targets))
        if min(remaining) >= 0 and max(remaining) <= slots - 1:
            result.extend((mask, *tail) for tail in membership_multisets(mask, remaining, slots - 1))
    return tuple(result)


def narrow_memberships(x_memberships, narrow_count):
    narrow_mask = (1 << narrow_count) - 1
    multiplicity = Counter(mask & narrow_mask for mask in x_memberships)
    mandatory = []
    for mask in sorted(multiplicity):
        complement = narrow_mask ^ mask
        if complement:
            mandatory.extend([complement] * max(0, 2 - multiplicity[complement]))
    free = SIZE - len(X) - len(mandatory)
    targets = tuple(4 - sum((mask >> i) & 1 for mask in mandatory) for i in range(narrow_count))
    if free < 0 or min(targets) < 0:
        return
    for additional in membership_multisets(1, targets, free):
        yield tuple(sorted((*mandatory, *additional)))


def typed_memberships(x_supports, width):
    x_memberships = tuple(mask_of(i for i, row in enumerate(x_supports) if row & (1 << v)) for v in X)
    narrow_count = len(X) if width == 2 else len(X) - 1
    for narrow in narrow_memberships(x_memberships, narrow_count):
        if width == 2:
            yield None, x_memberships + narrow + (0,) * (SIZE - len(X) - len(narrow)), "A" * len(narrow)
            continue

        groups = tuple(sorted(Counter(narrow).items()))
        wider_bit = 1 << narrow_count
        for way in PROFILES[width]:
            count_a = way.count("A")
            other = way.replace("A", "")
            selections = tuple(range(min(count_a, n) + 1) for _, n in groups)
            for already_present in product(*selections):
                new_a = count_a - sum(already_present)
                typed_count = len(narrow) + new_a + len(other)
                if new_a < 0 or len(X) + typed_count > SIZE:
                    continue
                a_masks = []
                for (mask, total), selected in zip(groups, already_present):
                    a_masks.extend([mask] * (total - selected))
                    a_masks.extend([mask | wider_bit] * selected)
                a_masks.extend([wider_bit] * new_a)
                membership = (x_memberships + tuple(a_masks) + (wider_bit,) * len(other)
                              + (0,) * (SIZE - len(X) - typed_count))
                yield way, membership, "A" * len(a_masks) + other


@lru_cache(maxsize=None)
def wider_extensions(groups, quotas, free):
    """Add two wider membership bits to the A vertices of three narrow cuts."""
    if not groups:
        return tuple(tuple(mask << 3 for mask in new)
                     for new in membership_multisets(1, quotas, free))
    (mask, count), *rest = groups
    extensions = []
    for extra in combinations_with_replacement(range(4), count):
        remaining = tuple(quota - sum(bool(bits & (1 << i)) for bits in extra)
                          for i, quota in enumerate(quotas))
        if min(remaining) >= 0:
            prefix = tuple(mask | (bits << 3) for bits in extra)
            extensions.extend(prefix + tail for tail in wider_extensions(tuple(rest), remaining, free))
    return tuple(extensions)


def mixed_memberships(x_supports, widths):
    x_memberships = tuple(mask_of(i for i, row in enumerate(x_supports) if row & (1 << v)) for v in X)
    for narrow in sorted(set(narrow_memberships(x_memberships, 3))):
        groups = tuple(sorted(Counter(narrow).items()))
        free = SIZE - len(X) - len(narrow)
        for ways in product(*(PROFILES[w] for w in widths[3:])):
            quotas = {kind: tuple(way.count(kind) for way in ways) for kind in TYPES}
            kinds = tuple(kind for kind in TYPES if kind != "A" and any(quotas[kind]))
            for masks in product(*(membership_multisets(1, quotas[kind], free) for kind in kinds)):
                other_count = sum(map(len, masks))
                if other_count > free:
                    continue
                other = tuple(mask << 3 for group in masks for mask in group)
                other_types = "".join(kind * len(group) for kind, group in zip(kinds, masks))
                for a_memberships in wider_extensions(groups, quotas["A"], free - other_count):
                    residual = SIZE - len(X) - len(a_memberships) - other_count
                    yield ((None, None, None, *ways),
                           x_memberships + a_memberships + other + (0,) * residual,
                           "A" * len(a_memberships) + other_types)


def crossing_bounds(width, way):
    deficit = sum(8 - TYPES[k][1] for k in way)
    surplus = 10 * width + sum(sum(TYPES[k]) for k in way) - 60
    if deficit == 4:
        return 2, 2 + surplus
    if surplus == 0:
        return max(0, deficit - 2), 2
    return 1, 3


def edge_assignments(available, rows, triangles):
    def search(on, off):
        while True:
            force_on, force_off = on, off
            undecided = available & ~(on | off)
            for mask, lower, upper in rows:
                have = (mask & on).bit_count()
                free = mask & undecided
                attainable = have + free.bit_count()
                if have > upper or attainable < lower:
                    return
                if have == upper:
                    force_off |= free
                if attainable == lower:
                    force_on |= free
            for triangle in triangles:
                count = (triangle & on).bit_count()
                if count == 3:
                    return
                if count == 2:
                    force_off |= triangle & ~on
            if force_on & force_off:
                return
            if (force_on, force_off) == (on, off):
                break
            on, off = force_on, force_off
        if not undecided:
            yield on
            return
        branch = min((mask & undecided for mask, _, _ in rows if mask & undecided),
                     key=int.bit_count, default=undecided)
        edge = branch & -branch
        yield from search(on, off | edge)
        yield from search(on | edge, off)

    yield from search(0, 0)


def high_cuts(width, way, membership, chosen_types):
    yield from selected_high_cuts((2, 2, 2, 2, width), (None, None, None, None, way),
                                  membership, chosen_types)


def selected_high_cuts(widths, ways, membership, chosen_types):
    degrees = (2,) * len(X) + tuple(TYPES[k][0] for k in chosen_types)
    supports = tuple(mask_of(v for v, mask in enumerate(membership) if mask & (1 << i)) for i in X)
    narrow_mask = mask_of(i for i in X if widths[i] == 2)
    allowed = [[] for _ in ALL_HIGH]
    for u, v in HIGH_PAIRS:
        left, right = membership[u], membership[v]
        if left & right or not (left | right):
            continue
        if u in X and (((left | right) & narrow_mask) != narrow_mask or not (right & (1 << u))):
            continue
        if v in X and not (left & (1 << v)):
            continue
        allowed[u].append(v)
        allowed[v].append(u)

    if any(len(allowed[v]) < degree for v, degree in enumerate(degrees)):
        return
    target_rows = [(v, allowed[v], degree, degree) for v, degree in enumerate(degrees)]
    for i, support in enumerate(supports):
        exceptional = widths[i] == 4 and ways[i] == "AC"
        wider_bounds = crossing_bounds(widths[i], ways[i]) if widths[i] != 2 else (2, 2)
        for v in ALL_HIGH:
            if support & (1 << v):
                continue
            exact = widths[i] == 2 or v == i or (membership[v] & narrow_mask and not exceptional)
            lower, upper = (2, 2) if exact else wider_bounds
            row = [w for w in allowed[v] if support & (1 << w)]
            if len(row) < lower:
                return
            target_rows.append((v, row, lower, upper))
    edges = [(u, v) for u, v in HIGH_PAIRS if v in allowed[u]]
    edge_bits = {edge: 1 << i for i, edge in enumerate(edges)}
    targets = {(sum(edge_bits[min(v, w), max(v, w)] for w in row), lower, upper)
               for v, row, lower, upper in target_rows}
    rows = sorted(targets, key=lambda r: (r[0].bit_count(), r))
    triangles = [edge_bits[a, b] | edge_bits[a, c] | edge_bits[b, c]
                 for a, b, c in combinations(ALL_HIGH, 3)
                 if (a, b) in edge_bits and (a, c) in edge_bits and (b, c) in edge_bits]
    available = (1 << len(edges)) - 1
    for chosen in edge_assignments(available, rows, triangles):
        adjacency = [0] * SIZE
        for index in vertices(chosen):
            u, v = edges[index]
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
        yield adjacency, supports


def discard_groups():
    for slots in product((-1, 0, 1), repeat=len(X)):
        used = tuple((i, slot) for i, slot in enumerate(slots) if slot >= 0)
        if used:
            marks = mask_of(i for i, _ in used)
            events = mask_of(2 * i + slot for i, slot in used)
            yield used, marks, events


GROUPS = tuple(discard_groups())


def possible_discarded_lows(width, way, chosen_types, adjacency, supports):
    allowance = (2, 2, 2, 2, 3 if width == 4 and way == "AC" else 2)
    unforced = mask_of(v for v, k in enumerate(chosen_types, len(X)) if k not in ("A", "C"))
    medium_shortage = width == 3 and way == "AAA"

    def allowed(low):
        return low.bit_count() <= 5 and all((s & low).bit_count() <= n for s, n in zip(supports, allowance))

    options = []
    for mark, support in enumerate(supports):
        entrants = tuple(vertices(support & ~adjacency[mark]))
        if len(entrants) != 4 or adjacency[mark] & ~support:
            raise AssertionError("A marked twelve must keep both old highs and have four entrants.")
        first, *others = entrants
        alternatives = []
        for partner in others:
            pairs = ((first, partner), tuple(v for v in others if v != partner))
            lows = tuple((1 << mark) | (mask_of(pair) & ~unforced) for pair in pairs)
            if all(allowed(low) for low in lows):
                alternatives.append(lows)
        if not alternatives:
            return False
        options.append(alternatives)

    for choices in product(*options):
        by_event = [[] for _ in range(2 * len(X))]
        for used, assigned_marks, events in GROUPS:
            low = 0
            for mark, slot in used:
                low |= choices[mark][slot]
            extra = low & X_MASK & ~assigned_marks
            if extra and (not medium_shortage or extra != 1 << X[-1] or supports[-1] & low & X_MASK):
                continue
            if not allowed(low):
                continue
            for event in vertices(events):
                by_event[event].append(events)

        @lru_cache(maxsize=None)
        def partition(remaining):
            if not remaining:
                return True
            event = (remaining & -remaining).bit_length() - 1
            return any(group & remaining == group and partition(remaining ^ group)
                       for group in by_event[event])

        if partition((1 << (2 * len(X))) - 1):
            return True
    return False


def mixed_discarded_lows(widths, ways, chosen_types, adjacency, supports):
    """Try unordered swaps with both wider cuts and their low-sharing allowances."""
    unforced = mask_of(v for v, k in enumerate(chosen_types, len(X)) if k not in ("A", "C"))
    allowance = tuple(3 if width == 4 and way == "AC" else 2 for width, way in zip(widths, ways))
    medium = mask_of(i for i in X if widths[i] == 3 and ways[i] == "AAA")

    @lru_cache(maxsize=None)
    def permitted(low):
        return (low.bit_count() <= 5
                and all((low & support).bit_count() <= n for support, n in zip(supports, allowance))
                and all(not (adjacency[v] & low) for v in vertices(low)))

    choices = []
    for mark, support in enumerate(supports):
        entrants = support & ~adjacency[mark]
        first, *others = vertices(entrants)
        if len(others) != 3 or adjacency[mark] & ~support:
            raise ValueError("A marked twelve must keep both old highs and have four entrants.")
        alternatives = []
        for partner in others:
            pair = (1 << first) | (1 << partner)
            left = (1 << mark) | (pair & ~unforced)
            right = (1 << mark) | ((entrants & ~pair) & ~unforced)
            if permitted(left) and permitted(right):
                alternatives.append((left, right))
        if not alternatives:
            return False
        choices.append(alternatives)

    @lru_cache(maxsize=None)
    def group(components):
        # Each mandatory bare edge to a mark demands one discarded slot at it.
        for index, (marks, low) in enumerate(components):
            missing = low & X_MASK & ~marks
            required = (missing & ~medium) | mask_of(
                mark for mark in vertices(missing & medium) if supports[mark] & low & X_MASK
            )
            if required:
                required &= -required
                break
        else:
            return True
        for other, (more, neighbors) in enumerate(components):
            if more & required and not (marks & more) and permitted(low | neighbors):
                keep = [part for i, part in enumerate(components) if i not in (index, other)]
                keep.append((marks | more, low | neighbors))
                if group(tuple(sorted(keep))):
                    return True
        return False

    return any(group(tuple((1 << i, low) for i, pair in enumerate(pairs) for low in pair))
               for pairs in product(*choices))


def fixed_mark_failure(screen):
    """Use maximal possible grades and minimal possible contact counts at untyped marks."""
    if not all(screen.domains):
        return "empty_domain"
    optimistic = tuple(max(domain) for domain in screen.domains)
    grades, sums, deficits = screen._support_values(optimistic)
    options = {}
    for v, fixed in enumerate(screen.fixed):
        if fixed < 0:
            continue
        choices = tuple(screen._terminal_options(v, grades, optimistic, sums, deficits))
        if not choices:
            return "fixed_terminal"
        options[v] = choices

    minimum = sum(min(domain) for domain in screen.domains)
    while True:
        exclusive = {v: min(choice[3] for choice in ways) for v, ways in options.items()}
        if minimum + 4 * sum(exclusive.values()) > 265:
            return "fixed_incidence"
        changed = False
        for v, ways in options.items():
            remaining = []
            for n, support, retained, amount in ways:
                if n in RESIDUAL:
                    demand = sum(max(0, f - (14 - n) * bool(support & (1 << w)))
                                 for w, f in exclusive.items() if w != v)
                    capacity = 5 * (n - support.bit_count()) - retained + RESIDUAL[n]
                    if demand > capacity:
                        continue
                remaining.append((n, support, retained, amount))
            if not remaining:
                return "fixed_cover"
            if len(remaining) != len(ways):
                options[v] = remaining
                changed = True
        if not changed:
            return None


def aaa_incidence(adjacency, low):
    """Check the inexpensive lower bound for the two common-narrow three-A rows."""
    clipped = [row & X_MASK for row in adjacency[:len(X)]]
    independence = max(mask.bit_count() for mask in independent_masks(clipped, X_MASK))
    minimum = 0
    maximum_b = []
    for row, fixed in zip(adjacency, low):
        h = row.bit_count()
        domain = ((fixed,) if fixed >= 0 else
                  tuple(c for c in range(8) if 6 <= h + c <= 11 and h + 2 * c <= 17
                        and (h + c < 11 or c >= 5)))
        if not domain:
            return "empty_domain"
        minimum += domain[0]
        maximum_b.append(h + domain[-1])
    demand = 28
    for mark, c in enumerate(low):
        if c != 7:
            continue
        # An eleven must keep all three old highs and add two highs. If it
        # fails even at maximal grades, the twelve guarantees 6 minus alpha(X).
        old = adjacency[mark]
        base = sum(maximum_b[v] for v in vertices(old))
        blocked = old | (1 << mark)
        for v in vertices(old):
            blocked |= adjacency[v]
        extras = tuple(v for v in ALL_HIGH if not (blocked & (1 << v)))
        if not any(base + maximum_b[x] + maximum_b[y] >= 51 and not (adjacency[x] & (1 << y))
                   for x, y in combinations(extras, 2)):
            demand += 6 - independence
    return "cheap_incidence" if minimum + 4 * demand > 265 else None


def replay_labels(adjacency, supports, chosen_types, counts, *, cheap_aaa):
    known = (8,) * len(X) + tuple(TYPES[k][1] for k in chosen_types)
    low = known + (-1,) * (SIZE - len(known))
    for completed in completions(adjacency, known):
        counts["completions"] += 1
        if cheap_aaa:
            verdict = aaa_incidence(completed, low)
            if verdict:
                counts[verdict] += 1
                continue
        screen = Projection(completed, low, supports)
        verdict = fixed_mark_failure(screen)
        if verdict:
            counts[verdict] += 1
            continue
        for labeling in screen.labels():
            verdict, _ = screen.classify(labeling, foreign_cover=True)
            if verdict == "survives":
                raise ValueError(f"Surviving label: {completed}, {supports}, {labeling}")
            counts[verdict] += 1


def replay(width):
    counts = Counter()
    for x_supports in x_support_patterns(width):
        counts["x_orbits"] += 1
        for way, membership, chosen_types in typed_memberships(x_supports, width):
            counts["profiles"] += 1
            for adjacency, supports in high_cuts(width, way, membership, chosen_types):
                counts["cuts"] += 1
                if possible_discarded_lows(width, way, chosen_types, adjacency, supports):
                    raise ValueError(f"Surviving projection: {width}, {way}, {membership}, {adjacency}")
    result = tuple(counts[key] for key in ("x_orbits", "profiles", "cuts"))
    if result != EXPECTED[width]:
        raise ValueError(f"Unexpected replay counts at width {width}: {result}")
    print(json.dumps({"width": width, **counts, "survivors": 0}), flush=True)


def replay_three_narrow(profile, *, atlas_only):
    widths = tuple(map(int, profile))
    counts = Counter(pairable=0)
    label_counts = Counter()
    viable = Counter()
    for index, x_supports in enumerate(support_patterns(widths)):
        counts["x_orbits"] += 1
        for ways, membership, chosen_types in mixed_memberships(x_supports, widths):
            counts["profiles"] += 1
            for adjacency, supports in selected_high_cuts(widths, ways, membership, chosen_types):
                counts["cuts"] += 1
                if not mixed_discarded_lows(widths, ways, chosen_types, adjacency, supports):
                    continue
                counts["pairable"] += 1
                viable[index] += 1
                if len(set(supports[:3])) != 1:
                    raise ValueError(f"Different narrow supports at orbit {index}: {supports}")
                if atlas_only:
                    continue
                common = x_supports == COMMON_NARROW
                if common and not adjacency[0] <= adjacency[1] <= adjacency[2]:
                    # The narrow marks are interchangeable in all five full
                    # supports in this orbit, so sort their high-neighbor masks.
                    continue
                replay_labels(adjacency, supports, chosen_types, label_counts,
                              cheap_aaa=common and ways[3:] == ("AAA", "AAA"))
    result = tuple(counts[key] for key in ("x_orbits", "profiles", "cuts", "pairable"))
    if (result, dict(viable)) != THREE_NARROW[profile]:
        raise ValueError(f"Unexpected three-narrow replay counts at {profile}: {result}, {dict(viable)}")
    print(json.dumps({"profile": profile, **counts, "pairable_orbits": viable,
                      "labels": dict(label_counts), "atlas_only": atlas_only}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--width", type=int, choices=(2, 3, 4), help="number of chosen X at the fifth mark")
    scope.add_argument("--three-narrow", choices=THREE_NARROW, help="the choices of X at all five marks")
    parser.add_argument("--atlas-only", action="store_true", help="verify the three-narrow projections only")
    args = parser.parse_args()
    if args.three_narrow:
        replay_three_narrow(args.three_narrow, atlas_only=args.atlas_only)
        return
    if args.atlas_only:
        parser.error("--atlas-only requires --three-narrow")
    for width in (args.width,) if args.width is not None else (2, 3, 4):
        replay(width)


if __name__ == "__main__":
    main()
