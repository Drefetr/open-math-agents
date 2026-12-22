"""Exclude the three possible local ten terminals at a (9,7) high."""

from itertools import combinations

from Order67TwelveWithoutSevenSpokeNineCheck import (
    bitmask,
    bits,
    compositions,
    possible,
    retained_supports,
)


FLOOR = {9: 52, 10: 63, 11: 74}
P = (10, 5)
MARKS = (
    (((10, 4), P, P, (9, 7)), False),
    ((P, P, P, (9, 6)), False),
    ((P, P, P, (9, 7)), True),
)
PAIR_MASKS = tuple(bitmask(pair) for pair in combinations(range(4), 2))


def marked_graphs(types, has_singleton):
    singleton_options = range(4) if has_singleton else (None,)
    for singleton in singleton_options:
        required = tuple(b - c - (i == singleton) for i, (b, c) in enumerate(types))
        for sizes in compositions(9 - has_singleton, len(PAIR_MASKS), 9):
            degrees = tuple(sum(count for mask, count in zip(PAIR_MASKS, sizes) if mask & (1 << i))
                            for i in range(4))
            if degrees != required:
                continue
            columns = [mask for mask, count in zip(PAIR_MASKS, sizes) for _ in range(count)]
            if singleton is not None:
                columns.append(1 << singleton)
            base = [0] * 4 + columns
            for i, support in enumerate(columns, 4):
                for j in bits(support):
                    base[j] |= 1 << i
            allowed = tuple((i, j) for i, j in combinations(range(4, 13), 2) if base[i] & base[j] == 0)
            for edge_mask in range(1 << len(allowed)):
                adj = base.copy()
                for edge in bits(edge_mask):
                    i, j = allowed[edge]
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
                yield adj


def optimistic_type(high_degree):
    bare = min(10, high_degree + 7)
    if bare == 10 and bare - high_degree > 5:
        bare = 9
    return bare, bare - high_degree


def main():
    total = 0
    for types, has_singleton in MARKS:
        count = 0
        for adj in marked_graphs(types, has_singleton):
            upper_types = types + tuple(optimistic_type(mask.bit_count()) for mask in adj[4:])
            if any(b < 6 or c < 0 for b, c in upper_types):
                continue
            b_upper, c_upper = zip(*upper_types)
            if all(possible(retained_supports(adj, i, *kind, floors=FLOOR, high_base=9,
                                              deficit_per_increment=2), b_upper, c_upper)
                   for i, kind in enumerate(types)):
                raise AssertionError((types, adj, upper_types))
            count += 1
        print(f"{types}: {count} marked high graphs excluded.", flush=True)
        total += count
    print(f"All {total} marked high graphs excluded.")


if __name__ == "__main__":
    main()
