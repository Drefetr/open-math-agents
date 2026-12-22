"""Replay five eight-spoke leaves attached to distinct outside mates."""

import argparse
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from five_paired import CHOSEN, OMITTED, cut_edges, joint_with_maximum
from projection import (
    bits, has_high_family, has_low_cover, known_good, labeled_graph, maximum_options,
    members, necessary_options, support_parameters,
)


S = CHOSEN
O = OMITTED
LEAVES = tuple(range(9, 14))
ROOT_SUPPORT = bits((*S, *LEAVES[2:]))
LOCAL_PAIRS = tuple(combinations(range(5), 2))
EDGE_INDEX = {edge: i for i, edge in enumerate(LOCAL_PAIRS)}
ATTACHMENTS = {
    1: (1, 0, 0, 0, 1, 1, 1, 1, 0),
    2: (1, 1, 0, 0, 1, 1, 1, 0, 0),
}
EXPECTED_SHAPE_COUNTS = {
    1: {
        "cuts": 6,
        "graphs": 399,
        "graphs with structural domains": 5,
        "labels before relabeling": 20,
        "labels": 20,
        "locally admissible": 11,
        "marked overlap": 2,
    },
    2: {
        "cuts": 44,
        "graphs": 3347,
        "graphs with structural domains": 364,
        "labels before relabeling": 5496,
        "labels": 5406,
        "locally admissible": 477,
        "marked overlap": 123,
    },
}
EXPECTED_MAX_COUNTS = {
    (12, 1): (2, 2),
    (12, 2): (123, 123),
    (13, 1): (2, 2),
    (13, 2): (65, 19),
}


def relabel_rows(rows, mates, permutation):
    changed = tuple(bits(permutation[v] for v in members(row)) for row in rows)
    return (*changed[:mates], *sorted(changed[mates:]))


def relabel_interior(edges, permutation):
    return bits(EDGE_INDEX[tuple(sorted((permutation[u], permutation[v])))]
                for i in members(edges) for u, v in (LOCAL_PAIRS[i],))


def cut_degrees(mates):
    if mates == 1:
        yield (1, 2, 2, 2), (2, 1, 1, 1, 2)
        return
    selected = (1, 1, 2, 2)
    omitted = (1, 1, 1, 2, 2)
    for j in (0, 3):
        yield selected, tuple(degree - (i == j) for i, degree in enumerate(omitted))
    for j in (0, 1, 2):
        yield tuple(degree + (i == j) for i, degree in enumerate(selected)), omitted


def cuts(mates, counts):
    if mates == 1:
        permutations_o = tuple((0, *middle, 4) for middle in permutations(range(1, 4)))
    else:
        permutations_o = tuple((*first, *last)
                               for first in permutations(range(3))
                               for last in permutations(range(3, 5)))
    seen = set()
    for selected, omitted in cut_degrees(mates):
        for crossing in cut_edges(selected, omitted):
            raw = tuple(bits(v - len(S) for u, v in crossing if u == row) for row in S)
            images = tuple(relabel_rows(raw, mates, p) for p in permutations_o)
            rows = min(images)
            if rows in seen:
                continue
            seen.add(rows)
            counts["cuts"] += 1
            high = tuple(sum(bool(row & (1 << u)) for row in rows) for u in range(5))
            stabilizer = tuple(p for p in permutations_o if relabel_rows(rows, mates, p) == rows)
            yield rows, high, stabilizer


def graphs(mates, counts):
    attached = ATTACHMENTS[mates]
    for rows, column_high, stabilizer in cuts(mates, counts):
        possible = tuple(
            k for k, (u, v) in enumerate(LOCAL_PAIRS)
            if not any(row & bits((u, v)) == bits((u, v)) for row in rows)
        )
        crossing = tuple((v, O[w]) for v, row in zip(S, rows, strict=True) for w in members(row))
        for flags in product((False, True), repeat=len(possible)):
            indices = tuple(k for k, present in zip(possible, flags, strict=True) if present)
            local = [0] * 5
            for k in indices:
                u, v = LOCAL_PAIRS[k]
                local[u] |= 1 << v
                local[v] |= 1 << u
            if any(local[u] & local[v] for k in indices for u, v in (LOCAL_PAIRS[k],)):
                continue
            high_o = tuple(n + row.bit_count() + attached[u]
                           for n, row, u in zip(column_high, local, O, strict=True))
            if any(not 2 <= h <= 5 for h, u in zip(high_o, O, strict=True) if attached[u]):
                continue
            key = bits(indices)
            if any(relabel_interior(key, p) < key for p in stabilizer):
                continue
            final_stabilizer = tuple(p for p in stabilizer if relabel_interior(key, p) == key)
            interior = tuple((O[u], O[v]) for k in indices for u, v in (LOCAL_PAIRS[k],))
            high_s = tuple(row.bit_count() + attached[v] for row, v in zip(rows, S, strict=True))
            counts["graphs"] += 1
            yield crossing + interior, (*high_s, *high_o), final_stabilizer


def labels(mates, high, stabilizer, counts):
    attached = ATTACHMENTS[mates]
    domains = tuple((9 - h,) if v in S or attached[v] else
                    range(max(0, 6 - h), min(7, 9 - h) + 1) for v, h in enumerate(high))
    for low in product(*domains):
        counts["labels before relabeling"] += 1
        if any(tuple(low[O[i]] for i in p) < low[4:] for p in stabilizer):
            continue
        counts["labels"] += 1
        yield low


def structural_domains(mates):
    mate_of = dict(zip(LEAVES, (v for v, c in enumerate(ATTACHMENTS[mates]) if c), strict=True))
    unassigned = tuple(v for v, c in enumerate(ATTACHMENTS[mates]) if not c)
    for mark in LEAVES:
        peer = tuple(v for v in LEAVES if v != mark)
        for outside in combinations(unassigned, 2):
            yield mark, bits((*peer, mate_of[mark], *outside))
        for omitted in peer:
            chosen_leaves = tuple(v for v in peer if v != omitted)
            for outside in combinations(unassigned, 3):
                yield mark, bits((*chosen_leaves, mate_of[mark], *outside))
            for outside in combinations(unassigned, 2):
                yield mark, bits((*chosen_leaves, mate_of[mark], mate_of[omitted], *outside))


def terminal_precheck(neighbors, degrees, candidate_rows):
    domains = {v: [] for v in LEAVES}
    for mark, support in candidate_rows:
        chosen = tuple(members(support))
        if any(neighbors[v] & support for v in chosen):
            continue
        cut = tuple((row & support).bit_count() for v, row in enumerate(neighbors)
                    if not support & (1 << v))
        if max(cut) > 2:
            continue
        # Grade 9 at each chosen high gives deficit 8-c = h-1.
        if sum(degrees[v] - 1 for v in chosen) + sum(2 - d for d in cut) - 1 <= 6:
            domains[mark].append((support, 12, 5, 0, 3))
    return domains


def low_good_initial(mates, alpha, neighbors, degrees, c):
    mate_mask = bits(v for v, count in enumerate(ATTACHMENTS[mates]) if count)
    # A grade-nine degree-three high's low append could reach only a
    # XIII with all five leaves and all of its old highs retained.
    return bits(v for v in range(14)
                if v in LEAVES or degrees[v] + c[v] == 9 and (
                    degrees[v] <= 2 or degrees[v] == 3 and
                    (alpha == 12 or bool(neighbors[v] & mate_mask))
                ))


def replay(mates, alpha):
    counts = Counter()
    joint = []
    candidate_rows = tuple(structural_domains(mates))
    for edges, high, stabilizer in graphs(mates, counts):
        residue = edges, ATTACHMENTS[mates], 0, 0, (0,) * 9
        neighbors, _, _, _ = labeled_graph(residue)
        degrees = (*high, *(1,) * 5)
        raw = terminal_precheck(neighbors, degrees, candidate_rows)
        if (ROOT_SUPPORT, 12, 5, 0, 3) not in raw[9]:
            raise ValueError(f"The fixed root has no twelve in {residue}")
        if not all(raw.values()):
            continue
        counts["graphs with structural domains"] += 1
        for low in labels(mates, high, stabilizer, counts):
            residue = edges, ATTACHMENTS[mates], 0, 0, low
            full = (*low, *(8,) * 5)
            grade_nine = bits(v for v, (h, c) in enumerate(zip(degrees, full, strict=True))
                              if h + c == 9)
            local = {v: tuple(row for row in rr if not row[0] & ~grade_nine)
                     for v, rr in raw.items()}
            if not all(local.values()):
                continue
            counts["locally admissible"] += 1
            domains = dict(local)
            domains[9] = ((ROOT_SUPPORT, 12, 5, 0, 3),)
            good = low_good_initial(mates, alpha, neighbors, degrees, full)
            if not has_high_family(domains, good):
                continue
            counts["marked overlap"] += 1
            params = tuple(support_parameters(neighbors, full))
            maxima = tuple(maximum_options(params, alpha))
            if not maxima:
                continue
            counts["maximum available"] += 1
            good |= known_good(neighbors, full, params, LEAVES, high=False, maximum_order=alpha)
            if not joint_with_maximum(domains, good, maxima):
                continue
            counts["joint maximum"] += 1
            verified_neighbors, verified_low, verified = necessary_options(residue, orders=(12,))
            if verified_neighbors != neighbors or verified_low != full or any(
                set(rows) != set(verified[v]) for v, rows in local.items()
            ):
                raise ValueError(f"The local domains differ from the general twelve test in {residue}")
            joint.append(residue)
    return counts, joint


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("alpha", type=int, choices=(12, 13))
    parser.add_argument("mates", type=int, choices=(1, 2),
                        help="number of selected outside mates in the rooted twelve")
    args = parser.parse_args()
    counts, joint = replay(args.mates, args.alpha)
    max_available, max_joint = EXPECTED_MAX_COUNTS[args.alpha, args.mates]
    covered = tuple(residue for residue in joint
                    if has_low_cover(residue, orders=(12,), maximum_order=args.alpha))
    counts["covered"] = len(covered)
    expected = {
        **EXPECTED_SHAPE_COUNTS[args.mates],
        "maximum available": max_available,
        "joint maximum": max_joint,
        "covered": 0,
    }
    if dict(counts) != expected:
        raise ValueError(f"Unexpected census {dict(counts)}, covered labels {covered}")
    print(json.dumps(dict(counts), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
