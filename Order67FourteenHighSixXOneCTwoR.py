"""Rooted projection census for six X, sole C, and two used R."""

from collections import Counter
import argparse
from itertools import combinations, combinations_with_replacement
import json


import Order67FourteenHighSixXOneCMixedGradeNine as common


X, C, R = common.X, common.C, common.R
R2 = common.S
TENS = common.TENS
GRADE = common.GRADE
vertices = common.vertices


def subsets(xs, size):
    return tuple(sum(1 << v for v in subset) for subset in combinations(xs, size))


def cuts(broad):
    left = (1, 2, 3, 4, C, R) if broad else (1, 2, 3, C, R, TENS[0])
    right = tuple(v for v in range(14) if v not in left)
    root = sum(1 << v for v in left)
    rhs = common.ALL ^ root
    pairs = subsets(right, 2)
    cc = subsets(right, 5)
    k = 4 if broad else 3
    weak_locations = tuple(v for v in right if v != 0) if broad else (-1,)
    for sorted_x in combinations_with_replacement(pairs, k):
        counts = tuple(sum(bool(row & (1 << v)) for row in sorted_x) for v in right)
        if max(counts) > 2:
            continue
        for weak in weak_locations:
            if broad and counts[right.index(weak)] == 2:
                continue
            gaps = tuple(2 - (v == weak) - count for v, count in zip(right, counts))
            one = sum(1 << v for v, gap in zip(right, gaps) if gap == 1)
            two = sum(1 << v for v, gap in zip(right, gaps) if gap == 2)
            for c_edges in cc:
                if c_edges & ~(one | two):
                    continue
                c_rem_two = two & ~c_edges
                c_rem_one = (one ^ (c_edges & one)) | (two & c_edges)
                if broad:
                    if c_rem_two or c_rem_one.bit_count() != 2:
                        continue
                    last = ((c_edges, c_rem_one),)
                else:
                    last = ((c_edges, rr, c_rem_two | (c_rem_one & ~rr))
                            for rr in pairs if rr & c_rem_two == c_rem_two
                            and not (rr & ~(c_rem_one | c_rem_two)))
                for generic in last:
                    adj = [0] * 14
                    for v, edges in zip(left, (*sorted_x, *generic)):
                        adj[v] = edges
                        for w in vertices(edges):
                            adj[w] |= 1 << v
                    yield adj, root, rhs, weak


def optional(base, root, rhs, weak):
    potential = tuple(v for v in vertices(rhs) if v in TENS or v == weak)
    pairs = [(v, w) for v, w in combinations(potential, 2) if not (base[v] & base[w])]
    for use in range(1 << len(pairs)):
        adj = base.copy()
        valid = True
        for i in vertices(use):
            v, w = pairs[i]
            if adj[v] & adj[w]:
                valid = False
                break
            adj[v] |= 1 << w
            adj[w] |= 1 << v
        if not valid or any(adj[v].bit_count() != 2 for v in (*X, R, R2)):
            continue
        labels = tuple(b - row.bit_count() for b, row in zip(GRADE, adj))
        if any(labels[v] not in common.TEN_SPOKES for v in TENS):
            continue
        yield adj, labels


def replay(mode):
    broad = mode == "broad"
    counts = Counter()
    for base, root, rhs, weak in cuts(broad):
        counts['cuts'] += 1
        if not common.canonical_columns(base, root):
            continue
        counts['canonical'] += 1
        for adj, labels in optional(base, root, rhs, weak):
            counts['typed'] += 1
            narrow = 0 if broad else (1 << R) | (1 << R2)
            domains = [tuple(common.supports(adj, labels, mark, root, narrow, not broad))
                       for mark in X]
            if not all(domains):
                continue
            counts["local"] += 1
            available = 0
            for options in domains:
                for support in options:
                    available |= support
            if available & common.GENERICS == common.GENERICS:
                counts["all_used"] += 1
        if counts["cuts"] % 100000 == 0:
            print(mode, json.dumps(dict(counts), sort_keys=True), flush=True)
    return counts


EXPECTED = {
    "broad": {"cuts": 250635, "canonical": 4162, "typed": 68076},
    "narrow": {"cuts": 331520, "canonical": 20495, "typed": 41564, "local": 132},
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", choices=tuple(EXPECTED))
    args = parser.parse_args()
    modes = (args.mode,) if args.mode is not None else EXPECTED
    for mode in modes:
        counts = replay(mode)
        if counts != EXPECTED[mode]:
            raise ValueError(f"{mode}: expected {EXPECTED[mode]}, found {dict(counts)}")
        print(mode, json.dumps(dict(counts), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
