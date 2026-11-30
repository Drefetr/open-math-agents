"""Replay the possible four-high terminals with two nonbare low edges."""

from itertools import combinations

from Order67ElevenMarkedNineCheck import marked_graphs
from Order67TwelveWithoutSevenSpokeNineCheck import bitmask, bits


ISOLATE = 13
FLOORS = {9: 52, 10: 63}

# In each profile, the last two selected highs have nonbare ordinary low edges.
PROFILES = (
    ((10, 5), (9, 7), (9, 4), (9, 4)),
    ((10, 5), (9, 7), (9, 4), (9, 3)),
    ((10, 5), (9, 6), (9, 4), (9, 4)),
    ((10, 4), (9, 7), (9, 4), (9, 4)),
    ((10, 5), (10, 5), (9, 4), (8, 6)),
    ((10, 5), (10, 5), (9, 4), (8, 5)),
    ((10, 5), (10, 5), (9, 3), (8, 6)),
    ((10, 5), (10, 4), (9, 4), (8, 6)),
)


def largest_type(high_degree):
    bare = min(10, high_degree + 7)
    if bare == 10 and bare - high_degree > 5:
        bare = 9
    return bare, bare - high_degree


def possible_terminal(adj, types, hub, has_nonbare_low):
    bare, low = types[hub]
    original = tuple(bits(adj[hub]))
    first_size = bare + int(has_nonbare_low)
    for n, floor in FLOORS.items():
        if n < first_size:
            continue
        steps = n - first_size
        center_excess = bare - steps - 2
        for count in range(min(steps, len(original)) + 1):
            retained_lows = max(0, low - steps + count)
            for lost in combinations(original, count):
                retained = adj[hub] ^ bitmask(lost)
                eligible = [i for i in range(14) if i != hub and not adj[hub] & (1 << i)
                            and not adj[i] & retained]
                for added_count in range(min(2 * steps, len(eligible)) + 1):
                    high_count = retained.bit_count() + added_count
                    if retained_lows > n - high_count or 5*n+5*high_count < floor+center_excess:
                        continue
                    for added in combinations(eligible, added_count):
                        added_mask = bitmask(added)
                        if any(adj[i] & added_mask for i in added):
                            continue
                        support = retained | added_mask
                        indices = tuple(bits(support))
                        bare_sum = 5 * (n - high_count) + sum(types[i][0] for i in indices)
                        if bare_sum < floor + center_excess:
                            continue
                        crossings = [(adj[i] & support).bit_count() for i in range(ISOLATE)
                                     if i != hub and not support & (1 << i)]
                        extra_excess = sum(max(0, d - 2) for d in crossings)
                        if bare_sum < floor + center_excess + extra_excess:
                            continue
                        deficit = sum(7 - types[i][1] for i in indices if i != ISOLATE)
                        shortage = sum(max(0, 2 - d) for d in crossings)
                        isolate_selected = (support >> ISOLATE) & 1
                        cap = 5*n + 26 + 3*isolate_selected - retained_lows
                        if cap - deficit - shortage >= floor:
                            return True
    return False


def main():
    total = 0
    for profile in PROFILES:
        high_contacts = sum(b - c for b, c in profile)
        checked = 0
        for adj in marked_graphs(profile, high_contacts == 17):
            optimistic = profile + tuple(largest_type(mask.bit_count()) for mask in adj[4:]) + ((8, 8),)
            if any(b < 6 or c < 0 for b, c in optimistic):
                continue
            checked += 1
            if sum(b == 10 for b, _ in optimistic) < 3:
                continue
            if all(possible_terminal(adj + [0], optimistic, i, i >= 2) for i in range(4)):
                raise AssertionError((profile, adj, optimistic))
        print(f"{profile}: {checked} high graphs excluded.", flush=True)
        total += checked
    print(f"All {total} high graphs excluded.")


if __name__ == "__main__":
    main()
