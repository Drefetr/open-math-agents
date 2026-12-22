"""High-cut replay for the deficit-one XIII after the nine-X reductions."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import argparse
import json


X = tuple(range(9))
V = (9, 10, 11)
P, A = 12, 13
X_MASK = (1 << len(X)) - 1
V_MASK = sum(1 << v for v in V)
PURE = X_MASK | V_MASK | (1 << A)
ALL = (1 << 14) - 1
OUTSIDE = (0, 5, 6, 7, 8, A)
DEMANDS = (2, 2, 2, 2, 2, 3)
PAIRS = tuple(combinations(range(len(OUTSIDE)), 2))
ROOT = sum(1 << i for i in (*X[1:5], *V, P))


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask(indices):
    return sum(1 << v for v in indices)


def graphs():
    for x_rows in combinations_with_replacement(PAIRS, 4):
        remaining = list(DEMANDS)
        for row in x_rows:
            for column in row:
                remaining[column] -= 1
        if min(remaining) < 0:
            continue
        for p_row in PAIRS:
            low = tuple(count - int(column in p_row) for column, count in enumerate(remaining))
            if min(low) < 0:
                continue
            v_columns = tuple(i for i, count in enumerate(low) for _ in range(count))
            assert len(v_columns) == 3
            rows = x_rows + tuple((v,) for v in v_columns) + (p_row,)
            adjacency = [0] * 14
            for v, row in zip((*X[1:5], *V, P), rows):
                for column in row:
                    w = OUTSIDE[column]
                    adjacency[v] |= 1 << w
                    adjacency[w] |= 1 << v
            yield tuple(adjacency)


# Other X count, chosen non-X mask, grade slack, cap for high shortage,
# number of low-pair swaps, guaranteed exclusive lows.
PROFILES = (
    (6, 0, 0, 4, 2, 2),
    (5, 1 << A, 0, 3, 2, 3),
    (5, V_MASK, 2, 1, 3, 4),
    (4, V_MASK | (1 << P), 1, 0, 3, 5),
)
ROWS = tuple((mask(xs) | non_x, xs + tuple(vertices(non_x)), slack, cap, swaps, exclusive,
              (27 + 2 * count) if swaps == 2 else (20 + count))
             for count, non_x, slack, cap, swaps, exclusive in PROFILES
             for xs in combinations(X, count))


def support_options(adjacency):
    options = [[] for _ in X]
    for support, chosen, slack, cap, swaps, exclusive, cover in ROWS:
        if any(adjacency[v] & support for v in chosen):
            continue
        marks = tuple(v for v in vertices(X_MASK & ~support)
                      if not adjacency[v] & ~support and (v != 0 or support == ROOT))
        if not marks:
            continue
        shortage = excess = 0
        for v in vertices(ALL ^ support):
            count = (adjacency[v] & support).bit_count()
            shortage += max(0, 2 - count)
            excess += max(0, count - 2)
        # Every candidate mark has exactly two crossings, so neither sum
        # needs a correction at the mark itself.
        if shortage <= cap and excess <= slack:
            allowance = min(slack - excess, cap - shortage)
            for v in marks:
                options[v].append((support, allowance, swaps, exclusive, cover))
    return options


def compatible(u, left, v, right):
    common = (left[0] & right[0] & PURE).bit_count()
    return ((not left[0] & (1 << v) or common <= right[2] + left[1])
            and (not right[0] & (1 << u) or common <= left[2] + right[1]))


def assignments(options):
    root, = options[0]
    menu = [options[0]] + [[row for row in options[v] if compatible(0, root, v, row)] for v in X[1:]]
    if not all(menu):
        return
    minimum = tuple(min(row[3] for row in subset) for subset in menu)
    order = tuple(sorted(X[1:], key=lambda v: len(menu[v])))
    choices = {0: root}

    def search(marks, exclusive):
        if not marks:
            yield tuple(choices[v] for v in X)
            return
        v, *rest = marks
        need = sum(minimum[w] for w in rest)
        for row in menu[v]:
            total = exclusive + row[3] + need
            if total - row[3] > row[4]:
                continue
            if any(total - old[3] > old[4] or not compatible(u, old, v, row)
                   for u, old in choices.items()):
                continue
            choices[v] = row
            yield from search(rest, exclusive + row[3])
            del choices[v]

    yield from search(order, root[3])


def check_template(adjacency, choices):
    """Check exactly the support and old-high data used by the low-pair proof."""
    assert all(row[1] == 0 for row in choices)
    thirteens = tuple(v for v in X if choices[v][2] == 3)
    assert thirteens[0] == 0
    assert all(choices[v][0] == ROOT and choices[v][3] == 5 for v in thirteens)
    core = tuple(vertices(ROOT & X_MASK))
    if len(thirteens) == 1:
        a = thirteens[0]
        assert all(choices[v][3] == 3 for v in X if v != a)
        left = tuple(v for v in core if choices[v][0] == choices[core[0]][0])
        right = tuple(v for v in core if v not in left)
        assert len(left) == len(right) == 2
        left_mates = tuple(vertices(adjacency[left[0]]))
        right_mates = tuple(vertices(adjacency[right[0]]))
        outside = set(X) - set(core) - {a}
        assert len(left_mates) == len(right_mates) == 2
        assert not set(left_mates) & set(right_mates)
        assert set(left_mates) | set(right_mates) == outside
        for side, mates in ((left, left_mates), (right, right_mates)):
            assert all(adjacency[v] == mask(mates) for v in side)
            assert all(adjacency[v] == mask(side) for v in mates)
        left_support = mask((a, A) + right + left_mates)
        right_support = mask((a, A) + left + right_mates)
        assert all(choices[v][0] == left_support for v in left + right_mates)
        assert all(choices[v][0] == right_support for v in right + left_mates)
        old_v, = vertices(adjacency[a] & V_MASK)
        assert adjacency[a] == mask((P, old_v))
        assert adjacency[P] == mask((a, A))
        assert adjacency[A] == ((V_MASK ^ (1 << old_v)) | (1 << P))
        return 'single'

    a, s = thirteens
    z = tuple(v for v in X if choices[v][3] == 2)
    l = tuple(v for v in X if choices[v][3] == 3)
    assert len(z) == 3 and len(l) == 4
    core_z = tuple(v for v in z if v in core)
    core_l = tuple(v for v in l if v in core)
    assert len(core_z) == len(core_l) == 2
    outside_z, = set(z) - set(core_z)
    outside_l = tuple(v for v in l if v not in core_l)
    assert all(choices[v][0] == mask(thirteens + l) for v in z)
    assert all(choices[v][0] == mask(thirteens + z + (A,)) for v in l)
    assert all(adjacency[v] == mask(outside_l) for v in core_z)
    assert all(adjacency[v] == mask(core_z) for v in outside_l)
    assert adjacency[outside_z] == mask(core_l)
    assert all(adjacency[v] == mask((outside_z, A)) for v in core_l)
    p_mates = tuple(v for v in thirteens if adjacency[v] & (1 << P))
    assert p_mates
    assert all(adjacency[v] & V_MASK for v in p_mates)
    return 'double'


def main(show_residues):
    stats = Counter()
    for adjacency in graphs():
        stats['graphs'] += 1
        options = support_options(adjacency)
        if not all(options):
            continue
        stats['local'] += 1
        found = False
        for choices in assignments(options):
            found = True
            stats['joint'] += 1
            template = check_template(adjacency, choices)
            stats[template] += 1
            if show_residues:
                print(json.dumps({'adjacency': adjacency, 'choices': choices, 'template': template}), flush=True)
        stats['feasible_graphs'] += found
    assert stats == Counter(graphs=6310, local=6310, feasible_graphs=39, joint=39, single=3, double=36), stats
    print(json.dumps(dict(stats)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--show-residues', action='store_true')
    main(parser.parse_args().show_residues)
