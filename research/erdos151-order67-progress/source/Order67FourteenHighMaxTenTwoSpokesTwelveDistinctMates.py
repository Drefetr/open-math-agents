"""Replay the T-present, two distinct daughter mates case at independence twelve.

The default root is an unattached T, which exists whenever any T exists:
every T row selects an unattached T. The attached-root lane audits the other
possible placement, and ``--kind both`` runs both lanes.
"""

import argparse
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import vertices


SIZE = 12
W = (1 << SIZE) - 1
MARKS = (1 << 12) | (1 << 13)
DAUGHTERS = (12, 13)
ROOT_SOURCE = 5
ROOT_W = (1 << 5) - 1
ROOT = ROOT_W | MARKS
MARK_LOWS = (8, 8)
DAUGHTER_RANKS = ((11, 5), (12, 6), (12, 7))
AUDIT_INTERVAL = 1021
EXPECTED = {
    "unattached": {
        "margin profiles": 82,
        "labeled cuts": 2232835,
        "cuts respecting T mates": 59219,
        "rooted cuts": 1165,
        "completed graphs": 399174,
        "audited T rounds": 402,
        "fixed T impossible": 398637,
        "optional T deletions": 2249,
        "upper T supports": 537,
        "rooted upper T supports": 429,
        "upper maximum XII": 429,
    },
    "attached": {
        "margin profiles": 66,
        "labeled cuts": 2719794,
        "cuts respecting T mates": 33446,
        "rooted cuts": 259,
        "completed graphs": 40706,
        "audited T rounds": 48,
        "fixed T impossible": 40704,
        "optional T deletions": 264,
        "upper T supports": 2,
        "rooted upper T supports": 1,
        "upper maximum XII": 1,
    },
}


def pinned_types():
    types = tuple((b, c) for b in range(7, 11) for c in (6, 7))
    return tuple(
        selected
        for selected in combinations_with_replacement(types, 5)
        if sum(b for b, _ in selected) >= 47 and sum(7 - c for _, c in selected) <= 1
    )


PROFILES = pinned_types()


def margins(types, mates):
    grade_sum = sum(b for b, _ in types)
    d = sum(7 - c for _, c in types)
    left = tuple(b - c for b, c in types)
    attached = int(ROOT_SOURCE in mates)
    other_mates = len(mates) - attached
    for mates_cross in combinations_with_replacement(range(1, 6), other_mates):
        for other_cross in combinations_with_replacement(range(1, 6), 6 - other_mates):
            # The six crossings at omitted nonsource W include the added
            # daughter edge at each nonsource mate.
            q = mates_cross + other_cross
            if sum(q) != grade_sum - 36 + d:
                continue
            if sum(max(0, 2 - a) for a in q) > 1 - d:
                continue
            if sum(max(0, a - 2) for a in q) > grade_sum - 47:
                continue
            right = (3 - attached, *(a - 1 for a in mates_cross), *other_cross)
            assert sum(left) == sum(right)
            yield left, right


def completions(cut, counts):
    graph = list(cut)
    edges = tuple(
        (u, v)
        for u, v in combinations(range(ROOT_SOURCE + 1, SIZE), 2)
        if not cut[u] & cut[v]
    )

    def visit(start):
        counts["completed graphs"] += 1
        yield tuple(graph)
        for i in range(start, len(edges)):
            u, v = edges[i]
            if graph[u] & graph[v]:
                continue
            graph[u] |= 1 << v
            graph[v] |= 1 << u
            yield from visit(i + 1)
            graph[u] ^= 1 << v
            graph[v] ^= 1 << u

    yield from visit(0)


def root_cuts(types, mates, colors, counts):
    fixed_t = tuple(i for i, pair in enumerate(types) if pair == (10, 7))
    mate_mask = sum(1 << v for v in mates)
    seen = set()
    for left, right in margins(types, mates):
        counts["margin profiles"] += 1
        for cut in bipartite_cuts(left, right):
            counts["labeled cuts"] += 1
            if any(cut[i] & mate_mask for i in fixed_t):
                continue
            counts["cuts respecting T mates"] += 1
            key = canonical(cut, labels=colors)
            if key not in seen:
                seen.add(key)
                counts["rooted cuts"] += 1
                yield cut


def is_t_rank(source, order, support):
    return order == 12 and (
        support == ROOT
        if source == ROOT_SOURCE
        else support.bit_count() == 7 and support & MARKS == MARKS
    )


def direct_t_options(adj, caps, h, source, mates):
    old = adj[source] & W
    barred = sum(1 << j for j in mates) | (1 << source)
    if old & barred:
        return ()
    if source == ROOT_SOURCE:
        supports = (ROOT_W,)
    else:
        candidates = W & ~(old | barred)
        for i in vertices(old):
            candidates &= ~adj[i]
        supports = (
            old | sum(1 << i for i in entrants)
            for entrants in combinations(vertices(candidates), 5 - old.bit_count())
        )
    viable = []
    for chosen in supports:
        if any(adj[i] & chosen for i in vertices(chosen)):
            continue
        support = chosen | MARKS
        grade_sum = sum(h[i] + caps[i] for i in vertices(chosen))
        if grade_sum < 47:
            continue
        deficit = sum(7 - caps[i] for i in vertices(chosen))
        crossings = tuple(
            (adj[i] & support).bit_count()
            for i in vertices(W & ~(chosen | 1 << source))
        )
        shortage = sum(max(0, 2 - q) for q in crossings)
        excess = sum(max(0, q - 2) for q in crossings)
        if deficit + shortage <= 1 and grade_sum >= 47 + excess:
            viable.append(support)
    return tuple(viable)


def audit_root(adj, h, initial):
    assert h[ROOT_SOURCE] == 3 and adj[ROOT_SOURCE] & ~ROOT == 0
    assert ROOT.bit_count() == 7 and not adj[ROOT_SOURCE] & 1 << ROOT_SOURCE
    assert all(not adj[i] & ROOT for i in vertices(ROOT))
    grade_w = sum(h[i] + initial[i] for i in range(ROOT_SOURCE))
    deficit = sum(7 - initial[i] for i in range(ROOT_SOURCE))
    crossings = tuple((adj[i] & ROOT).bit_count() for i in range(ROOT_SOURCE + 1, SIZE))
    assert sum(crossings) == grade_w - 36 + deficit
    assert all(q >= 1 for q in crossings)
    assert deficit + sum(max(0, 2 - q) for q in crossings) <= 1
    assert sum(max(0, q - 2) for q in crossings) <= grade_w - 47


def clip(adj, h, initial, mates, counts, *, check):
    caps = initial
    if min(caps) < 0 or any(hi + ci < 6 for hi, ci in zip(h, caps, strict=True)):
        counts["invalid type caps"] += 1
        return None
    while True:
        t = tuple(
            i for i, pair in enumerate(zip(h, caps, strict=True)) if pair == (3, 7)
        )
        actual = {i: set(direct_t_options(adj, caps, h, i, mates)) for i in t}
        if check:
            projection = HighProjection(
                adj, 12, isolate_count=0, upper_lows=caps + MARK_LOWS
            )
            sums = projection.sums(caps + MARK_LOWS)
            for i in t:
                expected = {
                    row.support
                    for row in projection.available(projection.patterns(i, 7), sums)
                    if is_t_rank(i, row.n, row.support)
                }
                if expected != actual[i]:
                    raise AssertionError((adj, caps, i, expected, actual[i]))
            counts["audited T rounds"] += 1
            HighProjection.patterns.cache_clear()
        missing = tuple(i for i in t if not actual[i])
        if not missing:
            return caps
        if any(i <= ROOT_SOURCE for i in missing):
            counts["fixed T impossible"] += 1
            return None
        counts["optional T deletions"] += len(missing)
        caps = tuple(6 if i in missing else c for i, c in enumerate(caps))


def direct_daughter_options(adj, caps, source):
    """Check the three centered ranks directly from the fixed graph."""
    old = adj[source]
    peer = MARKS ^ (1 << source)
    grades = tuple(c + row.bit_count() for c, row in zip(caps, adj, strict=True))
    supports = set()
    for n, width in DAUGHTER_RANKS:
        retained = old if n == 11 else old | peer
        candidates = ((1 << len(adj)) - 1) & ~(retained | (1 << source))
        for v in vertices(retained):
            candidates &= ~adj[v]
        for extra in combinations(vertices(candidates), width - retained.bit_count()):
            chosen = retained | sum(1 << v for v in extra)
            if any(adj[v] & chosen for v in vertices(chosen)):
                continue
            crossings = (
                (adj[v] & chosen).bit_count()
                for v in range(len(adj))
                if v != source and not chosen & (1 << v)
            )
            excess = shortage = 0
            for q in crossings:
                excess += max(0, q - 2)
                shortage += max(0, 2 - q)
            floor = 49 if n == 11 else 58 + 5 * (width - 6)
            budget = 8 if n == 11 else width - 1
            grade = sum(grades[v] for v in vertices(chosen))
            deficit = sum(8 - caps[v] for v in vertices(chosen))
            if grade >= floor + excess and deficit + shortage <= budget:
                supports.add((n, chosen))
    return supports


def check_daughters(adj, caps, counts):
    lows = caps + MARK_LOWS
    shape = HighProjection(adj, 12, isolate_count=0, upper_lows=lows)
    try:
        sums = shape.sums(lows)
        if not shape.possible(shape.global_options, sums):
            return
        counts["upper maximum XII"] += 1
        menus = []
        for i in DAUGHTERS:
            menu = {
                (row.n, row.support)
                for row in shape.available(shape.patterns(i, 8), sums)
            }
            direct = direct_daughter_options(adj, lows, i)
            if direct != menu:
                raise ValueError(
                    f"Daughter menu disagreement at {i}: {adj}, {lows}, {direct ^ menu}"
                )
            menus.append(menu)
        if all(menus):
            raise ValueError(
                f"Unexpected rooted survivor: adjacency {adj}, caps {lows}, menus {menus}"
            )
    finally:
        HighProjection.patterns.cache_clear()


def replay(kind):
    mates = (ROOT_SOURCE, ROOT_SOURCE + 1) if kind == "attached" else (6, 7)
    memberships = tuple(int(i in mates) for i in range(SIZE))
    mate_mask = sum(1 << i for i in mates)
    total = Counter()
    profiles = []
    if len(PROFILES) != 21:
        raise ValueError(f"Expected 21 root type profiles, found {len(PROFILES)}")
    for profile, types in enumerate(PROFILES):
        fixed = tuple(c for _, c in types) + (7,)
        colors = tuple(
            (
                i < ROOT_SOURCE,
                i == ROOT_SOURCE,
                i in mates,
                fixed[i] if i <= ROOT_SOURCE else -1,
            )
            for i in range(SIZE)
        )
        counts = Counter()
        seen = set()
        for cut in root_cuts(types, mates, colors, counts):
            for graph in completions(cut, counts):
                adj = explicit_adjacency(graph, memberships, 0)
                degree = tuple(row.bit_count() for row in adj[:SIZE])
                caps = fixed + tuple(
                    min(
                        7,
                        10 - degree[i],
                        6 if degree[i] == 3 and graph[i] & mate_mask else 7,
                    )
                    for i in range(ROOT_SOURCE + 1, SIZE)
                )
                check = counts["completed graphs"] % AUDIT_INTERVAL == 1
                if check:
                    audit_root(adj, degree, caps)
                caps = clip(adj, degree, caps, mates, counts, check=check)
                if caps is None:
                    continue
                counts["upper T supports"] += 1
                key = canonical(graph, labels=colors)
                if key in seen:
                    continue
                seen.add(key)
                counts["rooted upper T supports"] += 1
                check_daughters(adj, caps, counts)
        total.update(counts)
        report = {
            "kind": kind,
            "profile": profile,
            "pinned types": types,
            "counts": counts,
        }
        profiles.append(report)
        print(json.dumps(report), flush=True)
    if dict(total) != EXPECTED[kind]:
        raise ValueError(f"Unexpected {kind} census totals: {dict(total)}")
    result = {"kind": kind, "totals": total, "profiles": profiles, "survivors": 0}
    print(json.dumps({"kind": kind, "totals": total, "survivors": 0}), flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kind", choices=(*EXPECTED, "both"), default="unattached")
    parser.add_argument(
        "--record-counts",
        type=Path,
        help="write verified census counts to this explicit path",
    )
    args = parser.parse_args()
    kinds = tuple(EXPECTED) if args.kind == "both" else (args.kind,)
    observed = {kind: replay(kind) for kind in kinds}
    if args.record_counts:
        args.record_counts.write_text(
            json.dumps(observed, indent=2) + "\n", encoding="utf-8"
        )


if __name__ == "__main__":
    main()
