"""Replay the five-X cases with terminals of width two or three."""

import argparse
from collections import Counter
from itertools import combinations, product
import json

from Order67FourteenHighFiveXNoY import (
    PROFILES, TYPES, X, mask_of, mixed_discarded_lows, replay_labels,
    selected_high_cuts, support_patterns,
)
from Order67TerminalScreen import SIZE, vertices


KINDS = "CDRA"
LOW_GOOD = "AC"
PAIRS = tuple(combinations(X, 2))
COLUMN_MASKS = range(1, 1 << len(X))
CONSUMES = {
    mask: tuple(k for k, (i, j) in enumerate(PAIRS)
                if mask & (1 << i) and mask & (1 << j))
    for mask in COLUMN_MASKS
}
BITS = {mask: tuple(vertices(mask)) for mask in COLUMN_MASKS}
BASE = {"A": 4, "C": 4, "D": -1, "R": -1}


def shared_limits(x_supports):
    """Available common A/C choices after the common marked highs."""
    return tuple(
        2 - (x_supports[i] & x_supports[j]).bit_count()
        if x_supports[i] & (1 << j) or x_supports[j] & (1 << i)
        else SIZE
        for i, j in PAIRS
    )


def column_multisets(target, available, caps, low_good):
    """Assign each known type a sorted list of nonempty terminal memberships."""
    masks = tuple(mask for mask in COLUMN_MASKS if all(target[i] for i in BITS[mask]))
    remain = list(target)
    budget = list(caps)
    chosen = []

    def extend(start, slots, left):
        if left == 0:
            yield tuple(chosen), tuple(budget)
            return
        if slots == 0 or max(remain) > slots:
            return
        for k in range(start, len(masks)):
            mask = masks[k]
            hits = BITS[mask]
            if any(not remain[i] for i in hits):
                continue
            shared = CONSUMES[mask] if low_good else ()
            if any(budget[i] == 0 for i in shared):
                continue
            for i in hits:
                remain[i] -= 1
            for i in shared:
                budget[i] -= 1
            chosen.append(mask)
            yield from extend(k, slots - 1, left - len(hits))
            chosen.pop()
            for i in shared:
                budget[i] += 1
            for i in hits:
                remain[i] += 1

    yield from extend(0, available, sum(target))


def typed_memberships(x_supports, profiles):
    marked = tuple(mask_of(i for i in X if x_supports[i] & (1 << v)) for v in X)
    caps = shared_limits(x_supports)
    if min(caps) < 0:
        return
    targets = tuple((kind, tuple(p.count(kind) for p in profiles))
                    for kind in KINDS if any(kind in p for p in profiles))

    def fill(k, available, remaining, memberships, types):
        if k == len(targets):
            yield marked + memberships + (0,) * available, types
            return
        kind, target = targets[k]
        lower_other = sum(max(t) for _, t in targets[k + 1:])
        for columns, after in column_multisets(
                target, available - lower_other, remaining, kind in LOW_GOOD):
            yield from fill(k + 1, available - len(columns), after,
                            memberships + columns, types + kind * len(columns))

    yield from fill(0, SIZE - len(X), caps, (), "")


def weighted_charge_floor(adjacency, supports, types):
    """Keep the passive labels optimistic and charge only retained old deficits."""
    used = len(X) + len(types)
    passive = range(used, SIZE)
    deficits = [0] * len(X) + [8 - TYPES[k][1] for k in types]
    for q in passive:
        h = adjacency[q].bit_count()
        # Edges between two passive highs were left out. Any added edges
        # only decrease this upper bound for q's low bare degree.
        deficits.append(max(1, h - 3))
    charge = 0
    for support in supports:
        charge += 8 + sum(deficits[v] for v in vertices(support))
        charge += sum(max(0, 2 - (adjacency[q] & support).bit_count()) for q in passive)
    for v, kind in enumerate(types, len(X)):
        charge += BASE[kind] + sum(min(4, deficits[w]) for w in vertices(adjacency[v]))
    return charge


def replay(widths):
    counts = Counter()
    options = [("AAAA",) if width == 2 else PROFILES[width] for width in widths]
    for x_supports in support_patterns(widths):
        counts["x_patterns"] += 1
        for profiles in product(*options):
            counts["profile_choices"] += 1
            for membership, types in typed_memberships(x_supports, profiles):
                counts["memberships"] += 1
                for adjacency, supports in selected_high_cuts(widths, profiles, membership, types):
                    counts["cuts"] += 1
                    if weighted_charge_floor(adjacency, supports, types) > 106:
                        counts["charge"] += 1
                        continue
                    if not mixed_discarded_lows(widths, profiles, types, adjacency, supports):
                        counts["swaps"] += 1
                        continue
                    counts["after_swaps"] += 1
                    replay_labels(adjacency, supports, types, counts, cheap_aaa=False)
        if counts["x_patterns"] % 5 == 0:
            print(json.dumps({"widths": widths, **counts}), flush=True)
    return counts


EXPECTED = {
    "33333": {"x_patterns": 13, "profile_choices": 13312, "memberships": 304174,
              "cuts": 654, "charge": 654},
    "23333": {"x_patterns": 76, "profile_choices": 19456, "memberships": 510469,
              "cuts": 44, "charge": 32, "swaps": 12},
    "22333": {"x_patterns": 204, "profile_choices": 13056,
              "memberships": 556843, "cuts": 92,
              "charge": 88, "swaps": 4},
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", nargs="?", choices=tuple(EXPECTED))
    args = parser.parse_args()
    profiles = (args.widths,) if args.widths is not None else EXPECTED
    for profile in profiles:
        counts = replay(tuple(map(int, profile)))
        if counts != EXPECTED[profile]:
            raise ValueError(f"{profile}: expected {EXPECTED[profile]}, found {dict(counts)}")
        print(json.dumps({"widths": profile, **counts}), flush=True)


if __name__ == "__main__":
    main()
