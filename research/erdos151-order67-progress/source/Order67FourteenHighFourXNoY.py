"""Replay the four-X, no-Y exclusion when each X selects two other X.

Enumerate high supports, their exact bare crossings, and necessary conditions
on shared discarded lows. The terminal screen then excludes the exact low
degree assignments on the remaining bare high graphs.
"""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json

from Order67TerminalScreen import Projection, SIZE, edge_assignments, vertices


X_COUNT = 4
X = tuple(range(X_COUNT))
X_MASK = (1 << X_COUNT) - 1
HIGH_PAIRS = tuple(combinations(range(SIZE), 2))


def mask_of(indices):
    return sum(1 << vertex for vertex in indices)


def support_patterns():
    choices = [tuple(combinations((v for v in X if v != mark), 2)) for mark in X]
    renamings = tuple(permutations(X))
    for rows in product(*choices):
        masks = tuple(mask_of(row) for row in rows)
        smallest = min(
            tuple(sorted((rename[mark], tuple(sorted(rename[v] for v in row)))
                         for mark, row in enumerate(rows)))
            for rename in renamings
        )
        if tuple(enumerate(rows)) == smallest:
            yield masks


@lru_cache(maxsize=None)
def membership_multisets(first, required, places):
    """Positive membership masks in sorted order with given column sums."""
    if not any(required):
        return ((),)
    if not places:
        return ()
    result = []
    for membership in range(first, X_MASK + 1):
        remaining = tuple(n - ((membership >> mark) & 1) for mark, n in enumerate(required))
        if min(remaining) >= 0:
            result.extend(
                (membership,) + tail
                for tail in membership_multisets(membership, remaining, places - 1)
            )
    return tuple(result)


def membership_profiles(g, x_supports):
    x_memberships = tuple(mask_of(i for i, row in enumerate(x_supports) if row & (1 << v)) for v in X)
    if g == 0:
        for a in membership_multisets(1, (4,) * X_COUNT, SIZE - X_COUNT):
            residual = (0,) * (SIZE - X_COUNT - len(a))
            yield x_memberships + a + residual, (8,) * X_COUNT + (7,) * len(a)
        return

    for c in membership_multisets(1, (1,) * X_COUNT, X_COUNT):
        for a in membership_multisets(1, (2,) * X_COUNT, SIZE - X_COUNT - 1 - len(c)):
            residual = (0,) * (SIZE - X_COUNT - 1 - len(c) - len(a))
            yield (x_memberships + (X_MASK,) + c + a + residual,
                   (8,) * (X_COUNT + 1) + (6,) * len(c) + (7,) * len(a))


def known_high_degree(vertex, low_degree):
    if vertex < X_COUNT:
        return 2
    return {8: 1, 7: 3, 6: 5}[low_degree]


def bare_projections(membership, fixed, supports):
    """Generate the cuts first. Edges between unnamed highs can be added later."""
    allowed = []
    edge = {}
    incident = [0] * SIZE
    neighbor = [dict() for _ in range(SIZE)]
    for u, v in HIGH_PAIRS:
        u_supports, v_supports = membership[u], membership[v]
        if (u_supports & v_supports) or not (u_supports | v_supports):
            continue
        if u < X_COUNT and (u_supports | v_supports) != X_MASK:
            continue
        bit = 1 << len(allowed)
        allowed.append((u, v))
        edge[u, v] = bit
        incident[u] |= bit
        incident[v] |= bit
        neighbor[u][v] = bit
        neighbor[v][u] = bit

    targets = {(incident[v], known_high_degree(v, c)) for v, c in enumerate(fixed)}
    for v, chosen_in in enumerate(membership):
        for i, support in enumerate(supports):
            if not (chosen_in & (1 << i)):
                targets.add((sum(bit for w, bit in neighbor[v].items() if support & (1 << w)), 2))
    if any(target > row.bit_count() for row, target in targets):
        return
    triangles = [edge[a, b] | edge[a, c] | edge[b, c]
                 for a, b, c in combinations(range(SIZE), 3)
                 if (a, b) in edge and (a, c) in edge and (b, c) in edge]
    rows = sorted(targets, key=lambda item: (item[0].bit_count(), item))
    for selected in edge_assignments((1 << len(allowed)) - 1, rows, triangles):
        adjacency = [0] * SIZE
        for index in vertices(selected):
            u, v = allowed[index]
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
        yield adjacency


def possible_discarded_lows(adjacency, supports, *, unforced=0):
    """Require a feasible sharing of the eight pairs of entrants across lows."""
    def permitted(low):
        return low.bit_count() <= 5 and all((low & support).bit_count() <= 2 for support in supports)

    choices = []
    for mark, support in enumerate(supports):
        entrants = tuple(vertices(support & ~adjacency[mark]))
        if len(entrants) != 4 or adjacency[mark] & ~support:
            raise AssertionError("The cut must keep two old highs and introduce four others.")
        first, *other = entrants
        alternatives = []
        for partner in other:
            left = mask_of((mark, first, partner)) & ~unforced
            right = mask_of((mark, *(v for v in other if v != partner))) & ~unforced
            if permitted(left) and permitted(right):
                alternatives.append((left, right))
        if not alternatives:
            return False
        choices.append(alternatives)

    # One actual low can fill at most one slot of each mark. Its adjacency to
    # another X requires that it also be discarded at that X. A support either
    # chooses every other X or retains only lows exclusive to its mark.
    for pairs in product(*choices):
        admissible = [[] for _ in range(2 * X_COUNT)]
        for slots in product((-1, 0, 1), repeat=X_COUNT):
            used = [(i, slot) for i, slot in enumerate(slots) if slot >= 0]
            if not used:
                continue
            union = 0
            for i, slot in used:
                union |= pairs[i][slot]
            if (union & X_MASK) != mask_of(i for i, _ in used) or not permitted(union):
                continue
            filled = mask_of(2 * i + slot for i, slot in used)
            for event in vertices(filled):
                admissible[event].append(filled)

        @lru_cache(maxsize=None)
        def partition(left):
            if not left:
                return True
            first = (left & -left).bit_length() - 1
            return any(bits & left == bits and partition(left ^ bits) for bits in admissible[first])

        if partition((1 << (2 * X_COUNT)) - 1):
            return True
    return False


def completions(adjacency, fixed):
    optional = tuple(combinations(range(len(fixed), SIZE), 2))

    def add(index):
        if index == len(optional):
            yield adjacency.copy()
            return
        yield from add(index + 1)
        u, v = optional[index]
        if not (adjacency[u] & adjacency[v]):
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
            yield from add(index + 1)
            adjacency[u] ^= 1 << v
            adjacency[v] ^= 1 << u

    yield from add(0)


def screen_labels(adjacency, fixed, supports, stats, *, optimistic_marks=()):
    projection = Projection(adjacency, fixed + (-1,) * (SIZE - len(fixed)), supports)
    stats["completions"] += 1
    if optimistic_marks and not projection.optimistic_at(optimistic_marks):
        stats["optimistic_terminal"] += 1
        return
    for c in projection.labels():
        stats["labels"] += 1
        verdict, _ = projection.classify(c, foreign_cover=True)
        if verdict == "survives":
            raise SystemExit(f"Surviving label: {adjacency}, {fixed}, {supports}, {c}")
        stats[verdict] += 1


def membership_census(g):
    irregular = Counter()
    allowed_shared = ((), (7,), (7, 7)) if g == 0 else ((8,), (8, 7))
    for pattern, x_supports in enumerate(support_patterns()):
        stats = Counter(profiles=0, two_support_profiles=0, bare_cuts=0, low_pairings=0)
        omitted = tuple(next(vertices(X_MASK & ~(side | (1 << mark))))
                        for mark, side in enumerate(x_supports))
        for membership, fixed in membership_profiles(g, x_supports):
            stats["profiles"] += 1
            supports = tuple(mask_of(v for v, row in enumerate(membership) if row & (1 << i)) for i in X)
            distinct = set(supports)
            if len(distinct) == 2:
                left, right = sorted(distinct)
                # The stage with two supports enumerates all cuts on these
                # types, including cuts that cannot have discarded lows.
                if not (left & right & X_MASK) and (left | right) & X_MASK == X_MASK:
                    shared = tuple(fixed[v] for v in vertices(left & right))
                    if shared in allowed_shared:
                        stats["two_support_profiles"] += 1
                        continue
            for adjacency in bare_projections(membership, fixed, supports):
                stats["bare_cuts"] += 1
                if not possible_discarded_lows(adjacency, supports):
                    continue
                stats["low_pairings"] += 1
                if any(omitted[omitted[i]] != i for i in X):
                    raise SystemExit(f"Unexpected X support pattern: {x_supports}")
                if g == 0 and len(distinct) in (3, 4):
                    irregular["bare_cuts"] += 1
                    for completed in completions(adjacency, fixed):
                        screen_labels(completed, fixed, supports, irregular)
                else:
                    raise SystemExit(f"Unexpected supports: {supports}")
        print(json.dumps({"g": g, "pattern": pattern, **stats}), flush=True)
    print(json.dumps({"g": g, "three_or_four_supports": dict(irregular)}), flush=True)


def cycle_partitions(size, first=2):
    if size == 0:
        yield ()
    else:
        for part in range(first, size + 1):
            for tail in cycle_partitions(size - part, part):
                yield (part, *tail)


def cross_cycles(parts):
    width = sum(parts)
    start = 0
    for part in parts:
        for i in range(part):
            yield start + i, width + start + i
            yield start + (i + 1) % part, width + start + i
        start += part


def cycle_renamings(parts):
    width = sum(parts)
    starts = [sum(parts[:i]) for i in range(len(parts))]
    coordinates = [tuple(product((-1, 1), range(part))) for part in parts]
    for order in permutations(range(len(parts))):
        if any(parts[i] != parts[j] for i, j in enumerate(order)):
            continue
        for rotations in product(*coordinates):
            for swap_sides in (0, 1):
                rename = [0] * (2 * width)
                for i, (j, (reflection, offset)) in enumerate(zip(order, rotations)):
                    for vertex in range(2 * parts[i]):
                        image = (reflection * vertex + 2 * offset + swap_sides) % (2 * parts[i])
                        old = starts[i] + vertex // 2 + (vertex % 2) * width
                        new = starts[j] + image // 2 + (image % 2) * width
                        rename[old] = new
                yield rename


def difference_types(g, parts):
    width = sum(parts)
    renamings = tuple(cycle_renamings(parts))
    side_types = []
    for side in (tuple(range(width)), tuple(range(width, 2 * width))):
        options = []
        for x in combinations(side, 2):
            if g:
                options.extend((x, (c,)) for c in side if c not in x)
            else:
                options.append((x, ()))
        side_types.append(options)
    unseen = {(mask_of(x0 + x1), mask_of(c0 + c1))
              for (x0, c0), (x1, c1) in product(*side_types)}
    while unseen:
        x, c = min(unseen)
        yield x, c
        for rename in renamings:
            unseen.discard((mask_of(rename[v] for v in vertices(x)),
                            mask_of(rename[v] for v in vertices(c))))


def common_contacts(g, overlap):
    if g == 0:
        if overlap == 0:
            yield ()
        elif overlap == 1:
            yield (mask_of((0, 1, 2)),)
        else:
            # Two common A each see three of the four residual highs. By
            # relabeling, the two triples either agree or miss different highs.
            first = mask_of((1, 2, 3))
            yield first, first
            yield first, mask_of((0, 2, 3))
    elif overlap == 1:
        yield (1,)
    else:
        # Name the V mate first. The common A may or may not also see it.
        yield 1, mask_of((1, 2, 3))
        yield 1, mask_of((0, 2, 3))


def residual_rows(targets, degrees):
    if sum(degrees) != sum(targets):
        return

    def assign(index, remaining, rows):
        if index == len(degrees):
            if not any(remaining):
                yield rows
            return
        for hits in combinations((i for i, amount in enumerate(remaining) if amount), degrees[index]):
            mask = mask_of(hits)
            counts = tuple(amount - ((mask >> i) & 1) for i, amount in enumerate(remaining))
            yield from assign(index + 1, counts, (*rows, mask))

    yield from assign(0, targets, ())


def two_support_cuts(g, overlap, parts):
    width = 6 - overlap
    crossing = tuple(cross_cycles(parts))
    common = tuple(range(2 * width, 2 * width + overlap))
    open_vertices = tuple(range(2 * width + overlap, SIZE))
    for x, c in difference_types(g, parts):
        x_vertices = tuple(vertices(x))
        c_vertices = tuple(vertices(c))
        a_vertices = tuple(v for v in range(2 * width) if not ((x | c) & (1 << v)))
        names = (*x_vertices, *common[:g], *c_vertices, *a_vertices, *common[g:], *open_vertices)
        rename = {v: i for i, v in enumerate(names)}
        fixed = (8,) * (X_COUNT + g) + (6,) * len(c_vertices) + (7,) * (len(a_vertices) + overlap - g)
        supports = tuple(mask_of(rename[v] for v in range(2 * width + overlap)
                                 if v in common or (v < width) != (mark < width))
                         for mark in x_vertices)
        left = tuple(v for v in sorted(c_vertices + a_vertices) if v < width)
        right = tuple(v for v in sorted(c_vertices + a_vertices) if v >= width)
        left_degrees = tuple(3 if c & (1 << v) else 1 for v in left)
        right_degrees = tuple(3 if c & (1 << v) else 1 for v in right)
        for overlap_rows in common_contacts(g, overlap):
            targets = tuple(2 - sum((row >> r) & 1 for row in overlap_rows)
                            for r in range(len(open_vertices)))
            for left_rows, right_rows in product(residual_rows(targets, left_degrees),
                                                 residual_rows(targets, right_degrees)):
                contacts = dict(zip(common + left + right, overlap_rows + left_rows + right_rows))
                if any(contacts.get(u, 0) & contacts.get(v, 0) for u, v in crossing):
                    continue
                residual_edges = [(u, open_vertices[r]) for u, row in contacts.items() for r in vertices(row)]
                adjacency = [0] * SIZE
                for u, v in (*crossing, *residual_edges):
                    a, b = rename[u], rename[v]
                    adjacency[a] |= 1 << b
                    adjacency[b] |= 1 << a
                yield adjacency, fixed, supports


def two_support_census(g):
    for overlap in range(g, 3):
        for cycles in cycle_partitions(6 - overlap):
            stats = Counter(bare_cuts=0, completions=0)
            for adjacency, fixed, supports in two_support_cuts(g, overlap, cycles):
                stats["bare_cuts"] += 1
                for completed in completions(adjacency, fixed):
                    screen_labels(completed, fixed, supports, stats,
                                  optimistic_marks=tuple(range(X_COUNT, len(fixed))))
            print(json.dumps({"g": g, "overlap": overlap, "cycles": cycles, **stats}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--g", choices=(0, 1), type=int, help="number of additional eight-spoke highs")
    parser.add_argument("--stage", choices=("membership", "two-supports", "all"), default="all")
    args = parser.parse_args()
    for g in range(2) if args.g is None else (args.g,):
        if args.stage in ("membership", "all"):
            membership_census(g)
        if args.stage in ("two-supports", "all"):
            two_support_census(g)


if __name__ == "__main__":
    main()
