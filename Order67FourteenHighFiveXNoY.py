"""Exclude at least four narrow terminals in the five-X, no-Y, no-V case."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json

from Order67TerminalScreen import SIZE, vertices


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


def mask_of(indices):
    return sum(1 << vertex for vertex in indices)


def x_support_patterns(width):
    widths = (2, 2, 2, 2, width)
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
    degrees = (2,) * len(X) + tuple(TYPES[k][0] for k in chosen_types)
    supports = tuple(mask_of(v for v, mask in enumerate(membership) if mask & (1 << i)) for i in X)
    wider = X[-1]
    wider_bit = 1 << wider
    narrow_mask = X_MASK if width == 2 else X_MASK ^ wider_bit
    exceptional = width == 4 and way == "AC"
    neighbors = [dict() for _ in ALL_HIGH]
    edges = []
    for u, v in HIGH_PAIRS:
        left, right = membership[u], membership[v]
        if left & right or not (left | right):
            continue
        if u in X and ((left | right) & narrow_mask) != narrow_mask:
            continue
        if width != 2 and ((u == wider and not (right & wider_bit)) or
                           (v == wider and not (left & wider_bit))):
            continue
        edge = 1 << len(edges)
        edges.append((u, v))
        neighbors[u][v] = edge
        neighbors[v][u] = edge

    targets = {(sum(neighbors[v].values()), degree, degree) for v, degree in enumerate(degrees)}
    for i, support in enumerate(supports):
        for v in ALL_HIGH:
            if support & (1 << v):
                continue
            row = sum(edge for w, edge in neighbors[v].items() if support & (1 << w))
            if width == 2 or i != wider or v == wider or (membership[v] & narrow_mask and not exceptional):
                bounds = (2, 2)
            else:
                bounds = crossing_bounds(width, way)
            targets.add((row, *bounds))
    if any(row.bit_count() < lower for row, lower, _ in targets):
        return
    rows = sorted(targets, key=lambda r: (r[0].bit_count(), r))
    triangles = [neighbors[a][b] | neighbors[a][c] | neighbors[b][c]
                 for a, b, c in combinations(ALL_HIGH, 3)
                 if b in neighbors[a] and c in neighbors[a] and c in neighbors[b]]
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, choices=(2, 3, 4), help="number of chosen X at the fifth mark")
    args = parser.parse_args()
    for width in (args.width,) if args.width is not None else (2, 3, 4):
        replay(width)


if __name__ == "__main__":
    main()
