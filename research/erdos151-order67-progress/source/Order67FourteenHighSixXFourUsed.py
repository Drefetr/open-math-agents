"""Replay the four-used six-X case after excluding widths two and five."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import json
import sys

from Order67FourteenHighSixXSevenUsedOtherGradeNine import canonical, mask
from Order67TerminalScreen import ALL, Projection, RESIDUAL, vertices


X = tuple(range(6))
USED = tuple(range(6, 10))
Q = tuple(range(10, 14))
XM = mask(X)
UM = mask(USED)
POOL = XM | UM
LABELS = {"R": (9, 7), "A": (10, 7), "D": (10, 6), "C": (11, 6)}
TYPES = {b - c: name for name, (b, c) in LABELS.items()}
W3 = ("AAA", "AAC", "AAD", "ACR")
W4 = ("AA", "AD", "DD", "AC", "DC", "CC")
COUNT_KEYS = ("cuts", "typed", "local", "union", "joint", "auxiliary", "foreign",
              "remaining", "orbits", "terminal", "incidence", "cover", "survives")
EXPECTED = {
    "AA": (8, 6680, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    "AD": (4, 1026, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    "DD": (4, 1026, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    "AC": (18, 1363, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    "DC": (18, 1363, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    "CC": (69, 1649, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    "AAA": (612, 17343, 774, 729, 729, 18, 567, 144, 8, 49221, 5886, 135, 0),
    "AAC": (415, 2303, 49, 46, 46, 7, 39, 0, 0, 0, 0, 0, 0),
    "AAD": (174, 1713, 66, 63, 63, 0, 63, 0, 0, 0, 0, 0, 0),
    "ACR": (98, 911, 11, 9, 9, 0, 9, 0, 0, 0, 0, 0, 0),
}


def root_targets(profile, right, unknown):
    deficit = sum(8 - LABELS[p][1] for p in profile)
    surplus = sum(LABELS[p][0] - 10 for p in profile)
    if profile in W4:
        shortages = [z for z in product(range(3), repeat=4) if sum(z) == 4 - deficit]
        ex_rows = [z for z in product(range(3), repeat=2) if sum(z) == surplus]
        for shortage, excess in product(shortages, ex_rows):
            change = dict(zip(Q, (-s for s in shortage))) | dict(zip(unknown, excess))
            yield tuple(2 + change.get(v, 0) for v in right), None
    elif profile == "AAA":
        for weak in right:
            if weak != 0:
                yield tuple(2 - (v == weak) for v in right), weak
    elif profile == "AAC":
        for heavy in (*unknown, *Q):
            yield tuple(2 + (v == heavy) for v in right), None
    else:
        yield (2,) * len(right), None


def generic_rows(right, degrees, goals):
    if not degrees:
        if not any(goals):
            yield ()
        return
    open_names = tuple(i for i, target in enumerate(goals) if target)
    if any(goals[i] > len(degrees) for i in open_names):
        return
    compulsory = tuple(i for i in open_names if goals[i] == len(degrees))
    choices = tuple(i for i in open_names if i not in compulsory)
    extra = degrees[0] - len(compulsory)
    if extra < 0 or extra > len(choices):
        return
    for chosen in combinations(choices, extra):
        row = tuple((*compulsory, *chosen))
        remaining = tuple(goal - (i in row) for i, goal in enumerate(goals))
        for tail in generic_rows(right, degrees[1:], remaining):
            yield (mask(right[i] for i in row), *tail)


def cuts(profile):
    width = 6 - len(profile)
    chosen_x = tuple(range(1, 1 + width))
    chosen_gen = USED[:len(profile)]
    left = (*chosen_x, *chosen_gen)
    right = tuple(v for v in range(14) if v not in left)
    unknown = USED[len(profile):]
    degrees = tuple(LABELS[p][0] - LABELS[p][1] for p in profile)
    pairs = tuple(mask(pair) for pair in combinations((v for v in right if v not in Q), 2))
    for targets, weak in root_targets(profile, right, unknown):
        for x_rows in combinations_with_replacement(pairs, width):
            residual = tuple(aim - sum(bool(row & (1 << v)) for row in x_rows)
                             for v, aim in zip(right, targets))
            if min(residual) < 0:
                continue
            for rows in generic_rows(right, degrees, residual):
                cut = [0] * 14
                for v, row in zip(left, (*x_rows, *rows)):
                    cut[v] = row
                    for w in vertices(row):
                        cut[w] |= 1 << v
                # These column orders coexist with sorted X rows at the minimum row-mask sequence.
                if canonical(cut, left, unknown) and canonical(cut, left, Q):
                    yield cut, left, unknown, weak


def completions(cut, unknown, weak):
    free = (*unknown, *Q)
    if weak in X:
        assert len(unknown) == 1
        v, = unknown
        if cut[weak] & cut[v]:
            return
        cut = cut.copy()
        cut[weak] |= 1 << v
        cut[v] |= 1 << weak
    pairs = tuple((v, w) for v, w in combinations(free, 2) if not cut[v] & cut[w])

    def extend(adj, position):
        if position == len(pairs):
            degrees = tuple(row.bit_count() for row in adj)
            if any(degrees[v] not in TYPES for v in unknown):
                return
            assert all(degrees[v] == 2 for v in X)
            names = tuple(TYPES[degrees[v]] for v in USED)
            yield tuple(adj), names
            return
        v, w = pairs[position]
        yield from extend(adj, position + 1)
        if adj[v] & adj[w] or any(adj[z].bit_count() == 5 for z in (v, w) if z in unknown):
            return
        adj[v] |= 1 << w
        adj[w] |= 1 << v
        yield from extend(adj, position + 1)
        adj[v] ^= 1 << w
        adj[w] ^= 1 << v

    yield from extend(cut, 0)


def local_rows(adj, names, mark, min_width, max_width, fixed):
    old = adj[mark]
    if any(adj[v] & old for v in vertices(old)):
        return
    pool = POOL & ~(old | (1 << mark))
    for v in vertices(old):
        pool &= ~adj[v]
    candidates = (fixed,) if fixed else (old | mask(seq) for seq in combinations(vertices(pool), 4))
    for support in candidates:
        width = (support & XM).bit_count()
        if not min_width <= width <= max_width or old & support != old:
            continue
        selected = tuple(vertices(support))
        if any(adj[v] & support for v in selected):
            continue
        chosen_names = tuple(names[v - 6] for v in selected if v >= 6)
        grade = 10 * width + sum(LABELS[p][0] for p in chosen_names)
        deficit = sum(8 - LABELS[p][1] for p in chosen_names)
        if deficit > 4 or grade < 60:
            continue
        cross = tuple((adj[v] & support).bit_count() for v in vertices(ALL & ~support))
        shortage = sum(max(0, 2 - d) for d in cross)
        excess = sum(max(0, d - 2) for d in cross)
        if deficit + shortage <= 4 and grade - excess >= 60:
            yield support


def joint_supports(domains, good):
    order = sorted(X, key=lambda v: len(domains[v]))
    assigned = []

    def visit(position, union):
        if position == len(order):
            if union & UM == UM:
                yield tuple(support for _, support in sorted(assigned))
            return
        mark = order[position]
        for support in domains[mark]:
            if any(((other & (1 << mark)) or (support & (1 << v))) and
                   (other & support & good).bit_count() > 2 for v, other in assigned):
                continue
            assigned.append((mark, support))
            yield from visit(position + 1, union | support)
            assigned.pop()

    yield from visit(0, 0)


def auxiliary_cover(adj, names, supports):
    fixed = (8,) * 6 + tuple(LABELS[p][1] for p in names) + (-1,) * 4
    projection = Projection(adj, fixed, supports)
    if not all(projection.domains):
        return "auxiliary"
    c = tuple(max(values) for values in projection.domains)
    b, grades, deficits = projection._support_values(c)
    foreign = sum(2 + sum(8 - c[v] for v in vertices(support)) for support in supports)
    for mark in USED:
        choices = tuple(projection._terminal_options(mark, b, c, grades, deficits))
        if not choices:
            return "auxiliary"
        if not any(n not in RESIDUAL or
                   5 * (n - support.bit_count()) - r + RESIDUAL[n] +
                   (14 - n) * (support & XM).bit_count() >= foreign
                   for n, support, r, _ in choices):
            return "foreign"
    return "remaining"


def relabel_family(adj, support):
    """Relabel the graph and directed support rows together, preserving vertex roles."""
    outgoing = (*support, *(0,) * 8)
    incoming = tuple(mask(i for i, row in enumerate(support) if row & (1 << v))
                     for v in range(14))
    colors = (0,) * 6 + (1,) * 4 + (2,) * 4
    while True:
        keys = tuple((colors[v], *(tuple(sorted(colors[w] for w in vertices(matrix[v])))
                                  for matrix in (adj, outgoing, incoming))) for v in range(14))
        key_to_color = {key: i for i, key in enumerate(sorted(set(keys)))}
        new_colors = tuple(key_to_color[key] for key in keys)
        if new_colors == colors:
            break
        colors = new_colors

    groups = tuple(tuple(v for v, actual in enumerate(colors) if i == actual)
                   for i in range(max(colors) + 1))
    adj_lists = tuple(tuple(vertices(row)) for row in adj)
    support_lists = tuple(tuple(vertices(row)) for row in support)

    def relabel(parts):
        order = tuple(v for group in parts for v in group)
        inverse = [0] * 14
        for index, v in enumerate(order):
            inverse[v] = 1 << index
        return (tuple(sum(inverse[v] for v in adj_lists[w]) for w in order),
                tuple(sum(inverse[v] for v in support_lists[w]) for w in order[:6]))

    return min(map(relabel, product(*(permutations(group) for group in groups))))


def replay(profile):
    counts = Counter()
    remaining = Counter()
    broad = profile in W4
    max_width = 4 if broad else 3
    for cut, left, unknown, weak in cuts(profile):
        counts["cuts"] += 1
        root = mask(left)
        for adj, names in completions(cut, unknown, weak):
            counts["typed"] += 1
            domains = tuple(tuple(local_rows(adj, names, v, 3, max_width, root if v == 0 else 0))
                            for v in X)
            if not all(domains):
                continue
            counts["local"] += 1
            possible = 0
            for choices in domains:
                for support in choices:
                    possible |= support
            if possible & UM != UM:
                continue
            counts["union"] += 1
            good = XM | mask(v for v, p in zip(USED, names) if p in "AC")
            for family in joint_supports(domains, good):
                counts["joint"] += 1
                status = auxiliary_cover(adj, names, family)
                counts[status] += 1
                if status == "remaining":
                    if names != ("A",) * 4:
                        raise ValueError("Unexpected residual profile: " + str(names))
                    remaining[relabel_family(adj, family)] += 1

    counts["orbits"] = len(remaining)
    for (adj, family), multiplicity in sorted(remaining.items()):
        projection = Projection(adj, (8,) * 6 + (7,) * 4 + (-1,) * 4, family)
        for labels in projection.labels():
            status, _ = projection.classify(labels, foreign_cover=True)
            # Report outcomes in the original rooted census, including equivalent families.
            counts[status] += multiplicity
    return counts


if __name__ == "__main__":
    for mode in sys.argv[1:] or W4 + W3:
        if mode not in W4 + W3:
            raise ValueError("Unknown root mode: " + mode)
        counts = replay(mode)
        print(mode, json.dumps(dict(counts), sort_keys=True), flush=True)
        actual = tuple(counts[key] for key in COUNT_KEYS)
        if actual != EXPECTED[mode]:
            raise ValueError(f"{mode}: expected {EXPECTED[mode]}, found {actual}")
