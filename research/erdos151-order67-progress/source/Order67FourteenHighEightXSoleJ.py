"""Exclude three distinct marked supports for eight X and a sole J."""

import argparse
from collections import Counter
import json
from runpy import run_module
from types import SimpleNamespace

from Order67FourteenHighSevenXSoleVBroad import Support


X = tuple(range(8))
X_MASK = (1 << len(X)) - 1
GENERICS = tuple(range(8, 13))
PROFILES = {"5A": (5, "A", 1, 0), "5D": (5, "D", 0, 0), "4A": (4, "AA", 0, 0)}
FIELDS = ("row_patterns", "column_normalized", "cuts", "graphs", "local_fail",
          "joint", "two_supports", "labels_fail", "witness_fail")
EXPECTED = {
    "5A": (2, 37825, 432, 10594, 10592, 6, 0, 0, 6),
    "5D": (1, 9190, 115, 1145, 1145, 0, 0, 0, 0),
    "4A": (1, 17667, 481, 1663, 1629, 40, 34, 0, 6),
}


def kernels():
    """Configure private copies of the existing thirteen- and fourteen-high kernels."""
    cut = run_module("Order67FourteenHighSevenXSoleJ")
    cut.update(X=X, X_MASK=X_MASK, OTHER=GENERICS, PROFILES=PROFILES, PROFILE_VALUE={
        (width, types): (shortage, excess)
        for width, types, shortage, excess in PROFILES.values()
    })
    witness = run_module("Order67FourteenHighSevenXNoLowerSix")
    witness.update(X=X, X_MASK=X_MASK)
    return SimpleNamespace(**cut), witness["discarded_pairing"]


def upper_low_counts(degrees, supports):
    used = 0
    for support in supports:
        used |= support
    lows = [8] * len(X)
    for vertex in GENERICS:
        degree = degrees[vertex]
        upper = {3: 7, 4: 6}[degree] if used & (1 << vertex) else min(7, 10 - degree)
        if upper < max(0, 6 - degree):
            return None
        lows.append(upper)
    return (*lows, 8)


def run(root):
    cuts, discarded_pairing = kernels()
    stats = Counter()
    for partial, selected, outside in cuts.root_cuts(root, stats):
        for graph in cuts.completions(partial, outside):
            stats["graphs"] += 1
            degrees = tuple(neighbors.bit_count() for neighbors in graph)
            domains = [(selected,)]
            for mark in X[1:]:
                choices = tuple(option for option in cuts.terminal_options(graph, degrees, mark, 5)
                                if (not (selected & (1 << mark) or option & 1)
                                    or (selected & option).bit_count() <= 2))
                if not choices:
                    stats["local_fail"] += 1
                    break
                domains.append(choices)
            else:
                for supports in cuts.compatible_supports(domains, cuts.ALL):
                    stats["joint"] += 1
                    if len(set(supports)) < 3:
                        stats["two_supports"] += 1
                        continue
                    lows = upper_low_counts(degrees, supports)
                    if lows is None:
                        stats["labels_fail"] += 1
                        continue
                    # Append isolated J after constructing the active cut. All
                    # selected X, A and D have bare ordinary low edges.
                    options = tuple(Support(s, s, 0, 0, 0) for s in supports)
                    if discarded_pairing(tuple(graph) + (0,), options, lows):
                        raise ValueError(("Surviving assignment", root, graph, supports))
                    stats["witness_fail"] += 1
    if tuple(stats[key] for key in FIELDS) != EXPECTED[root]:
        raise ValueError(("Unexpected census", root, dict(stats)))
    print(json.dumps(dict(root=root, **stats, survivors=0)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", nargs="?", choices=PROFILES)
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else PROFILES:
        run(profile)
