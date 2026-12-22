"""Replay the high-graph exclusion at thirteen highs and independence twelve.

The manuscript supplies the packing floors and the local-neighborhood
reductions. This script enumerates necessary high-graph profiles only.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product


HIGH_COUNT = 13
FLOOR = {9: 52, 10: 63, 11: 74, 12: 84}
ABSENT_TYPES = {(9, 7), (10, 6), (10, 7)}
LEAF = (8, 7)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bitmask(vertices):
    return sum(1 << vertex for vertex in vertices)


@cache
def omitted_graphs(size):
    """One adjacency-mask tuple per triangle-free graph on the omitted highs."""
    pairs = tuple(combinations(range(size), 2))
    pair_index = {pair: index for index, pair in enumerate(pairs)}
    relabelings = [tuple(pair_index[tuple(sorted((p[i], p[j])))] for i, j in pairs)
                   for p in permutations(range(size))]
    seen = set()
    representatives = []
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        adj = [0] * size
        edges = tuple(bits(mask))
        for edge in edges:
            i, j = pairs[edge]
            if adj[i] & adj[j]:
                break
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        else:
            representatives.append(tuple(adj))
            seen.update(bitmask(relabeling[edge] for edge in edges) for relabeling in relabelings)
    return tuple(representatives)


def compositions(total, count, ceiling):
    if count == 0:
        if total == 0:
            yield ()
        return
    for value in range(min(ceiling, total) + 1):
        for rest in compositions(total - value, count - 1, ceiling):
            yield (value,) + rest


def leaf_distributions(leaf_count, crossings, allowed_shortage):
    """Allocate the selected degree-one highs to omitted highs by exact shortage."""
    for shortage in range(allowed_shortage + 1):
        for missing in compositions(shortage, len(crossings), 2):
            minimum = tuple(2 - miss - cross for miss, cross in zip(missing, crossings))
            if any(miss and need < 0 for miss, need in zip(missing, minimum)):
                continue
            leaves = [max(need, 0) for need in minimum]
            spare = leaf_count - sum(leaves)
            if spare < 0:
                continue
            saturated = [i for i, miss in enumerate(missing) if miss == 0]
            for parts in compositions(spare, len(saturated), spare):
                result = leaves.copy()
                for i, part in zip(saturated, parts):
                    result[i] += part
                yield result


def type_options(high_degree):
    return tuple((bare, bare - high_degree)
                 for bare in range(max(6, high_degree), min(10, high_degree + 7) + 1)
                 if (bare, bare - high_degree) not in ABSENT_TYPES)


def candidate_graphs(selected, leaf_count):
    omitted = HIGH_COUNT - selected
    for low_degrees in ((), (6,), (5,), (6, 6)):
        deficit = sum(7 - low for low in low_degrees)
        isolates = selected - leaf_count - len(low_degrees)
        if isolates < 0:
            continue
        for omitted_adj in omitted_graphs(omitted):
            independent = [mask for mask in range(1 << omitted)
                           if all((omitted_adj[i] & mask) == 0 for i in bits(mask))]
            for rows in combinations_with_replacement(independent, len(low_degrees)):
                types = tuple((low + row.bit_count(), low) for row, low in zip(rows, low_degrees))
                if any(kind not in type_options(row.bit_count()) for kind, row in zip(types, rows)):
                    continue
                raw = 5 * (12 - selected) + 8 * leaf_count + 7 * isolates + sum(bare for bare, _ in types)
                if raw < FLOOR[12] or leaf_count + sum(row.bit_count() for row in rows) < 2 * omitted - 2 + deficit:
                    continue
                crossings = tuple(sum((row >> i) & 1 for row in rows) for i in range(omitted))
                for leaves in leaf_distributions(leaf_count, crossings, 2 - deficit):
                    excess = sum(max(0, leaf + cross - 2) for leaf, cross in zip(leaves, crossings))
                    if raw - excess < FLOOR[12]:
                        continue
                    adj = list(omitted_adj) + list(rows)
                    for j, row in enumerate(rows, omitted):
                        for i in bits(row):
                            adj[i] |= 1 << j
                    representatives = []
                    for i, count in enumerate(leaves):
                        if count:
                            representatives.append(len(adj))
                        for _ in range(count):
                            adj[i] |= 1 << len(adj)
                            adj.append(1 << i)
                    adj.extend([0] * isolates)
                    options = [type_options(mask.bit_count()) for mask in adj[:omitted]]
                    if not all(options):
                        continue
                    options.extend((kind,) for kind in types)
                    options.extend([(LEAF,)] * leaf_count + [((7, 7),)] * isolates)
                    yield adj, options, representatives


def retained_supports(adj, hub, bare_degree, low_degree, *, floors=FLOOR,
                      high_base=8, deficit_per_increment=1):
    """Necessary terminal supports under the given floors and high-degree envelope.

    Each increment above high_base costs deficit_per_increment units of deficit.
    """
    original = tuple(bits(adj[hub]))
    for size, floor in floors.items():
        if size < bare_degree:
            continue
        steps = size - bare_degree
        centered_excess = bare_degree - steps - 2
        for removed_count in range(min(len(original), steps) + 1):
            retained_low = max(0, low_degree - steps + removed_count)
            deficit_budget = 5 * size + 26 - retained_low - floor
            if deficit_budget < 0:
                continue
            for removed in combinations(original, removed_count):
                retained_highs = adj[hub] ^ bitmask(removed)
                eligible = [i for i in range(HIGH_COUNT)
                            if i != hub and (adj[hub] & (1 << i)) == 0 and (adj[i] & retained_highs) == 0]
                for count in range(min(len(eligible), 2 * steps) + 1):
                    high_count = retained_highs.bit_count() + count
                    if retained_low > size - high_count:
                        continue
                    minimum_raw = floor + centered_excess
                    if 5 * size + 5 * high_count < minimum_raw:
                        continue
                    envelope = 5 * size + (high_base - 5) * high_count + deficit_budget // deficit_per_increment
                    if envelope < minimum_raw:
                        continue
                    for added in combinations(eligible, count):
                        added_mask = bitmask(added)
                        if any(adj[i] & added_mask for i in added):
                            continue
                        selected = retained_highs | added_mask
                        crossings = [(mask & selected).bit_count() for i, mask in enumerate(adj)
                                     if i != hub and (selected & (1 << i)) == 0]
                        allowance = deficit_budget - sum(max(0, 2 - cross) for cross in crossings)
                        if allowance < 0:
                            continue
                        excess = sum(max(0, cross - 2) for cross in crossings)
                        high_sum = minimum_raw + excess - 5 * (size - high_count)
                        yield tuple(bits(selected)), allowance, high_sum


def possible(supports, b, c):
    return any(sum(7 - c[i] for i in selected) <= allowance and sum(b[i] for i in selected) >= high_sum
               for selected, allowance, high_sum in supports)


def surviving_types(adj, options, leaves):
    @cache
    def supports(hub, bare, low):
        return tuple(retained_supports(adj, hub, bare, low))

    b_upper, c_upper = zip(*(choices[-1] for choices in options))
    degree_ten = {i for i, bare in enumerate(b_upper) if bare == 10}
    viable_ten = {i for i in degree_ten
                  if (c_upper[i] < 5 or any(j in degree_ten for j in bits(adj[i])))
                  and possible(supports(i, 10, c_upper[i]), b_upper, c_upper)}
    if not viable_ten:
        return
    leaf_probes = [supports(leaf, *LEAF) for leaf in leaves]
    if not all(possible(probe, b_upper, c_upper) for probe in leaf_probes):
        return
    for types in product(*options):
        b, c = zip(*types)
        hubs = {i for i in degree_ten if b[i] == 10}
        if not hubs or not hubs <= viable_ten:
            continue
        if any(c[i] == 5 and not any(j in hubs for j in bits(adj[i])) for i in hubs):
            continue
        if not all(possible(supports(i, b[i], c[i]), b, c) for i in hubs):
            continue
        if not all(possible(probe, b, c) for probe in leaf_probes):
            continue
        if all(possible(supports(i, b[i], c[i]), b, c) for i in range(HIGH_COUNT) if b[i] == 9):
            yield types


def main():
    total = 0
    for selected in range(8, 13):
        for leaf_count in range(5, selected + 1):
            count = 0
            for adj, options, leaves in candidate_graphs(selected, leaf_count):
                survivor = next(surviving_types(adj, options, leaves), None)
                if survivor is not None:
                    raise AssertionError((selected, leaf_count, adj, survivor))
                count += 1
            print(f"{selected} selected highs, {leaf_count} leaves: {count} profiles excluded.", flush=True)
            total += count
    print(f"All {total} high-graph profiles excluded.")


if __name__ == "__main__":
    main()
