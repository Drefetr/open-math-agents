"""Replay three cases with five X, no Y and one V.

The manuscript supplies the high-cut profiles for the exceptional broad
case, the fixed ordinary broad graph, and the mixed three-X terminal case.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json

from Order67FourteenHighFiveXNoY import edge_assignments, mask_of
from Order67TerminalScreen import ALL, Projection, SIZE, vertices


X = tuple(range(5))
X_MASK = (1 << len(X)) - 1
V = 5
V_BIT = 1 << V
BROAD_SUPPORT = (1, 2, 3, 4, 6, 7)
BROAD_MASK = mask_of(BROAD_SUPPORT)
OMISSIONS = (0, 5, 8, 9, 10, 11, 12, 13)
ROW_DEGREES = (2, 2, 2, 2, 3, 5)
COLUMN_PAIRS = tuple(mask_of(pair) for pair in combinations(range(6), 2))

# At an ordinary-width terminal its positive-deficit types are determined
# by high degree: A=(10,7) has three, D=(10,6) four, C=(11,6) five,
# and P=(11,5) six. Keys encode the count of X, presence of V, and the
# sorted high degrees of the positive-deficit choices.
TERMINALS = {
    (2, True, (3, 3, 5)): (0, 0),
    (3, False, (3, 3, 3)): (1, 0),
    (3, True, (3, 5)): (1, 0),
    (3, True, (4, 5)): (0, 0),
    (3, True, (3, 6)): (0, 0),
    (3, True, (5, 5)): (0, 1),
}

EXPECTED = {
    0: (2260, 300400, 0, 0),
    1: (2156, 167981, 0, 0),
    2: (479, 15636, 1, 0),
}
COUNTERS = ("cuts", "completions", "individual_terminals", "compatible_lists")
MIXED_SHAPES = {"edge": ((0, 1),), "path": ((0, 1), (0, 2))}
MIXED_EXPECTED = {"edge": (194, 75416, 0), "path": (22, 10702, 0)}


def subtract_column(degrees, column):
    return tuple(degree - ((column >> i) & 1) for i, degree in enumerate(degrees))


def equal_columns(degrees, first, left, columns):
    if not left:
        if not any(degrees):
            yield columns
        return
    if any(degree < 0 or degree > left for degree in degrees):
        return
    required = mask_of(i for i, degree in enumerate(degrees) if degree == left)
    allowed = mask_of(i for i, degree in enumerate(degrees) if degree > 0)
    for index in range(first, len(COLUMN_PAIRS)):
        col = COLUMN_PAIRS[index]
        if col & required == required and not col & ~allowed:
            yield from equal_columns(subtract_column(degrees, col), index, left - 1, (*columns, col))


def normalized_cuts(old_x):
    # The mark chooses two old high neighbors. The first four row positions
    # represent its interchangeable chosen X, followed by A and C.
    root_positions = (((4, 5),), ((0, 4), (0, 5)), ((0, 1),))[old_x]
    for positions in root_positions:
        mark = mask_of(positions)
        after_mark = subtract_column(ROW_DEGREES, mark)
        for leaf_position in range(6):
            leaf = 1 << leaf_position
            after_leaf = subtract_column(after_mark, leaf)
            for triple in combinations(range(6), 3):
                surplus = mask_of(triple)
                remaining = subtract_column(after_leaf, surplus)
                yield from equal_columns(remaining, 0, 5, (mark, leaf, surplus))


def bare_completions(columns):
    adjacency = [0] * SIZE
    for v, col in zip(OMISSIONS, columns):
        adjacency[v] = mask_of(BROAD_SUPPORT[i] for i in vertices(col))
        for u in vertices(adjacency[v]):
            adjacency[u] |= 1 << v
    # Vertices 0 and V already have their full high degree. Among the other
    # omissions an edge cannot join two vertices with a common chosen neighbor.
    optional = tuple((u, v) for u, v in combinations(OMISSIONS[2:], 2)
                     if not adjacency[u] & adjacency[v])

    def complete(index):
        if index == len(optional):
            yield tuple(adjacency)
            return
        u, v = optional[index]
        yield from complete(index + 1)
        if not adjacency[u] & adjacency[v]:
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
            yield from complete(index + 1)
            adjacency[u] ^= 1 << v
            adjacency[v] ^= 1 << u

    yield from complete(0)


def support_options(adjacency, high_degrees, allowed, mark):
    old = adjacency[mark]
    if old & ~allowed:
        return
    barred = (1 << mark) | old
    for v in vertices(old):
        barred |= adjacency[v]
    for new in combinations(vertices(allowed & ~barred), 4):
        added = mask_of(new)
        if any(adjacency[v] & added for v in new):
            continue
        support = old | added
        x_count = (support & X_MASK).bit_count()
        if x_count not in (2, 3):
            continue
        positive = tuple(sorted(high_degrees[v] for v in vertices(support & ~(X_MASK | V_BIT))))
        target = TERMINALS.get((x_count, bool(support & V_BIT), positive))
        if target is None:
            continue
        shortage, excess = 0, 0
        for v in vertices(ALL ^ (support | (1 << mark))):
            cross = (adjacency[v] & support).bit_count()
            shortage += max(0, 2 - cross)
            excess += max(0, cross - 2)
            if shortage > target[0] or excess > target[1]:
                break
        else:
            if (shortage, excess) == target:
                yield support


def compatible_lists(adjacency, counts):
    high_degrees = tuple(neighbors.bit_count() for neighbors in adjacency)
    allowed = X_MASK | V_BIT | mask_of(v for v in range(6, SIZE) if 3 <= high_degrees[v] <= 6)
    choices = []
    for mark in range(1, 5):
        options = tuple(support_options(adjacency, high_degrees, allowed, mark))
        if not options:
            return
        choices.append(options)
    counts["individual_terminals"] += 1

    # The two discarded lows at the broad mark each see the mark and two
    # entrants by bare edges. Every entrant is X, A or C and has only bare
    # ordinary low edges. Either recorded low with three selected contacts
    # would use excess at another terminal, which has no low excess to spend.
    first, *others = vertices(BROAD_MASK & ~adjacency[0])
    for partner in others:
        left = mask_of((0, first, partner))
        right = mask_of((0, *(v for v in others if v != partner)))
        lists = 1
        for options in choices:
            lists *= sum(support & left != left and support & right != right for support in options)
        counts["compatible_lists"] += lists


def replay(old_x):
    counts = Counter(dict.fromkeys(COUNTERS, 0))
    for cut in normalized_cuts(old_x):
        counts["cuts"] += 1
        for adjacency in bare_completions(cut):
            counts["completions"] += 1
            compatible_lists(adjacency, counts)
    observed = tuple(counts[key] for key in COUNTERS)
    if observed != EXPECTED[old_x]:
        raise SystemExit(f"Unexpected counts for {old_x} old X: {observed}")
    return dict(counts)


def replay_ordinary_broad():
    # The broad mark is 0. Its two old A are 7 and 8. The two other X
    # blocks own respectively A 9,10 and A 11,12. Vertex 6 is the A mate of V,
    # and vertex 13 is the residual high, of high bare degree six.
    edges = [(0, 7), (0, 8), (V, 6), (6, 7), (6, 8), (7, 13), (8, 13)]
    for marks, old_a in (((1, 2), (9, 10)), ((3, 4), (11, 12))):
        edges.extend(product(marks, old_a))
    edges.extend((v, 13) for v in range(9, 13))
    adjacency = [0] * SIZE
    for u, v in edges:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    supports = tuple(map(mask_of, (
        (1, 2, 3, 4, 7, 8),
        (0, 3, 4, 6, 9, 10),
        (0, 3, 4, 6, 9, 10),
        (0, 1, 2, 6, 11, 12),
        (0, 1, 2, 6, 11, 12),
    )))
    projection = Projection(adjacency, (8,) * 6 + (7,) * 7 + (-1,), supports)
    results = tuple((labels[13], *projection.classify(labels, foreign_cover=True))
                    for labels in projection.labels())
    expected = tuple((c, "incidence", bound) for c, bound in enumerate((269, 270, 271, 272, 273, 290)))
    if results != expected:
        raise SystemExit(f"Unexpected counts for the fixed ordinary broad graph: {results}")
    return results


def mixed_patterns(shape):
    fixed = set(MIXED_SHAPES[shape])
    old = tuple(mask_of(v if i == u else u for u, v in fixed if i in (u, v)) for i in X)
    options = []
    for i in X:
        choices = []
        for group in combinations((v for v in X if i != v), 3):
            selected = mask_of(group)
            if not old[i] & ~selected and not any(old[j] & selected for j in group):
                choices.append(selected)
        options.append(choices)

    renamings = [rename for rename in permutations(X)
                 if {tuple(sorted((rename[a], rename[b]))) for a, b in fixed} == fixed]
    for rows in product(*options):
        for using_v in range(1, X_MASK):
            for rename in renamings:
                moved = [0] * len(X)
                for i, row in enumerate(rows):
                    moved[rename[i]] = mask_of(rename[v] for v in vertices(row))
                if (mask_of(rename[i] for i in vertices(using_v)), tuple(moved)) < (using_v, rows):
                    break
            else:
                yield fixed, old, using_v, rows


@cache
def membership_multisets(first, allowed, targets, places):
    if not any(targets):
        return ((),)
    if not places or max(targets) > places:
        return ()
    results = []
    for mask in range(first, X_MASK + 1):
        if mask & ~allowed:
            continue
        remaining = subtract_column(targets, mask)
        if min(remaining) >= 0:
            results.extend((mask, *tail) for tail in membership_multisets(mask, allowed, remaining, places - 1))
    return tuple(results)


@cache
def set_partitions(bits):
    if not bits:
        return ((),)
    first = bits & -bits
    rest = bits ^ first
    results = []
    subset = rest
    while True:
        results.extend((first | subset, *tail) for tail in set_partitions(rest ^ subset))
        if not subset:
            return tuple(results)
        subset = (subset - 1) & rest


@cache
def extend_a_memberships(existing, using_v):
    # Each V-selecting support chooses one A. A block of these supports
    # chooses one common A, already present in an omitting support or new.
    multiplicities = Counter(existing)
    choices = (*sorted(multiplicities), 0)
    results = set()
    for blocks in set_partitions(using_v):
        for targets in product(choices, repeat=len(blocks)):
            used = Counter(targets)
            if any(used[mask] > total for mask, total in multiplicities.items()):
                continue
            assigned = [mask | block for mask, block in zip(targets, blocks)]
            assigned.extend(mask for mask, total in multiplicities.items() for _ in range(total - used[mask]))
            results.add(tuple(sorted(assigned)))
    return tuple(sorted(results))


def mixed_memberships(old, using_v, rows):
    x_memberships = tuple(mask_of(i for i in X if rows[i] & (1 << v)) for v in X)
    omitting = X_MASK ^ using_v
    mandatory = {}
    for v, membership in enumerate(x_memberships):
        # In an omitting support every omitted X receives both its high
        # contacts, and any selected X excludes its mates. These are the
        # exact appearances, within the omitting family, of each old A.
        complement = omitting & ~membership
        if complement:
            mandatory[complement] = max(mandatory.get(complement, 0), 2 - old[v].bit_count())
    fixed = tuple(sorted(mask for mask, count in mandatory.items() for _ in range(count)))
    targets = tuple((3 if omitting & (1 << i) else 0) - sum((mask >> i) & 1 for mask in fixed) for i in X)
    places = SIZE - V - 1
    if min(targets) < 0 or len(fixed) >= places:
        return
    for tail in membership_multisets(1, omitting, targets, places - len(fixed) - 1):
        initial = tuple(sorted(fixed + tail))
        for a_memberships in extend_a_memberships(initial, using_v):
            for c_memberships in set_partitions(using_v):
                left = places - len(a_memberships) - len(c_memberships)
                if left >= 0:
                    membership = x_memberships + (using_v,) + a_memberships + tuple(sorted(c_memberships)) + (0,) * left
                    degrees = (2,) * len(X) + (1,) + (3,) * len(a_memberships) + (5,) * len(c_memberships)
                    yield membership, degrees


def mixed_cuts(fixed, membership, degrees):
    using_v = membership[V]
    omitting = X_MASK ^ using_v
    supports = tuple(mask_of(v for v, choices in enumerate(membership) if choices & (1 << i)) for i in X)
    neighbors = [dict() for _ in range(SIZE)]
    edges = []
    required = []
    for a, b in combinations(range(SIZE), 2):
        left, right = membership[a], membership[b]
        # Edges between two unselected, untyped highs do not change any
        # tested degree or crossing. Forgetting them relaxes the cut.
        if left & right or not (left | right):
            continue
        if b in X and (a, b) not in fixed:
            continue
        if a in X and ((left | right) & omitting) != omitting:
            continue
        if (a in X and not right & (1 << a)) or (b in X and not left & (1 << b)):
            continue
        bit = 1 << len(edges)
        neighbors[a][b] = neighbors[b][a] = bit
        if (a, b) in fixed:
            required.append((bit, 1, 1))
        edges.append((a, b))
    if len(required) != len(fixed):
        return

    constraints = set(required)
    for v, degree in enumerate(degrees):
        constraints.add((sum(neighbors[v].values()), degree, degree))
    for i, chosen in enumerate(supports):
        for v in vertices(ALL ^ chosen):
            row = sum(bit for w, bit in neighbors[v].items() if chosen & (1 << w))
            if omitting & (1 << i):
                low = high = 1 if v == V else 2
            else:
                # Equal-size cut differences place the only possible
                # deficient high in every V-omitting support. Allowing any
                # number of these deficiencies is safe for this exclusion.
                low = 1 if v != i and membership[v] & omitting == omitting else 2
                high = 2
            constraints.add((row, low, high))
    if any(row.bit_count() < low for row, low, _ in constraints):
        return
    constraints = sorted(constraints, key=lambda item: (item[0].bit_count(), item))
    triangles = [neighbors[a][b] | neighbors[a][c] | neighbors[b][c]
                 for a, b, c in combinations(range(SIZE), 3)
                 if b in neighbors[a] and c in neighbors[a] and c in neighbors[b]]
    yield from edge_assignments((1 << len(edges)) - 1, constraints, triangles)


def replay_mixed(shape):
    counts = Counter(patterns=0, typed_memberships=0, cuts=0)
    for fixed, old, using_v, rows in mixed_patterns(shape):
        counts["patterns"] += 1
        for membership, degrees in mixed_memberships(old, using_v, rows):
            counts["typed_memberships"] += 1
            counts["cuts"] += sum(1 for _ in mixed_cuts(fixed, membership, degrees))
    observed = (counts["patterns"], counts["typed_memberships"], counts["cuts"])
    if observed != MIXED_EXPECTED[shape]:
        raise SystemExit(f"Unexpected counts for mixed supports on the {shape}: {observed}")
    return dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scopes = parser.add_mutually_exclusive_group()
    scopes.add_argument("--old-x", type=int, choices=range(3), action="append",
                        help="Select an exceptional broad scope by its number of old X")
    scopes.add_argument("--ordinary-broad", action="store_true", help="Check the fixed ordinary broad graph")
    scopes.add_argument("--mixed-three", choices=MIXED_SHAPES, help="Select a mixed three-X scope")
    args = parser.parse_args()
    all_scopes = args.old_x is None and not args.ordinary_broad and args.mixed_three is None
    if all_scopes or args.old_x is not None:
        for old_x in args.old_x if args.old_x is not None else range(3):
            print(json.dumps({"old_x": old_x, **replay(old_x)}), flush=True)
    if all_scopes or args.ordinary_broad:
        print(json.dumps({"ordinary_broad": replay_ordinary_broad()}), flush=True)
    if all_scopes or args.mixed_three is not None:
        for shape in MIXED_SHAPES if args.mixed_three is None else (args.mixed_three,):
            print(json.dumps({"mixed_three": shape, **replay_mixed(shape)}), flush=True)


if __name__ == "__main__":
    main()
