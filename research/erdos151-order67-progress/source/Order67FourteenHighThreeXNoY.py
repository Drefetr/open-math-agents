"""Replay the exactly-three-X, no-Y exclusion at order 67 and fourteen highs.

The manuscript supplies the saturated X cuts and the necessary local-terminal
and incidence inequalities. The replay searches bare high graphs and low
degrees. It deliberately leaves the ordinary graph and the individual low
edges unspecified.
"""

from collections import Counter
from itertools import combinations, product
import json

from Order67TerminalScreen import Projection, SIZE, edge_assignments, vertices


MATE_PAIRS = ((0, 1), (2, 3), (4, 5))
K = tuple(range(6, 11))
PAIRS = tuple(combinations(range(11), 2))
A, C, V = (3, 7), (5, 6), (1, 8)


def support_profiles(g):
    if g == 0:
        for t1, t2 in product(combinations(K, 2), repeat=2):
            choices = ((6, 7), t1, t2)
            yield choices, {v: A for v in set(range(6)) | set().union(*map(set, choices))}
    elif g == 1:
        for pair_choices in product((False, True), repeat=3):
            for t1, t2 in product(K[1:], repeat=2):
                choices = ((6, 7), (6, t1), (6, t2))
                label = {6: V}
                for pair, (_, t), old_c in zip(MATE_PAIRS, choices, pair_choices):
                    label[pair[0]] = A
                    label[pair[1]] = C if old_c else A
                    required = A if old_c else C
                    if t in label and label[t] != required:
                        break
                    label[t] = required
                else:
                    yield choices, label
    elif g == 2:
        yield ((6, 7),) * 3, {**{v: C for v in range(6)}, 6: V, 7: V}


def projections(choices, label):
    high_support = tuple(set(pair) | set(extra) for pair, extra in zip(MATE_PAIRS, choices))
    available = tuple(e for e in PAIRS if not any(set(e) <= side for side in high_support))
    edge_bit = {e: 1 << i for i, e in enumerate(available)}
    all_edges = (1 << len(available)) - 1

    def edge_set(v, subset):
        mask = 0
        for w in subset:
            if w == v:
                continue
            mask |= edge_bit.get(tuple(sorted((v, w))), 0)
        return mask

    # An omitted old mate already sees its own X. Every other omission
    # needs two crossings entirely within the non-X graph.
    rows = set()
    for side in high_support:
        for outside in range(11):
            if outside not in side:
                rows.add((edge_set(outside, side), 1 if outside < 6 else 2))
    for v, (h, _) in label.items():
        rows.add((edge_set(v, range(11)), h - (v < 6)))
    rows = sorted(rows, key=lambda row: (row[0].bit_count(), row))
    triangles = []
    for a, b, c in combinations(range(11), 3):
        edges = [(a, b), (a, c), (b, c)]
        if all(e in edge_bit for e in edges):
            triangles.append(sum(edge_bit[e] for e in edges))

    for on in edge_assignments(all_edges, rows, triangles):
        adj = [0] * SIZE
        for i, pair in enumerate(MATE_PAIRS):
            for v in pair:
                adj[i] |= 1 << (v + 3)
                adj[v + 3] |= 1 << i
        for edge in vertices(on):
            a, b = available[edge]
            adj[a + 3] |= 1 << (b + 3)
            adj[b + 3] |= 1 << (a + 3)
        for v in K:
            if v in label:
                continue
            h = adj[v + 3].bit_count()
            if not any(6 <= h + c <= 11 and h + 2 * c <= 17 and (h + c != 11 or c >= 5)
                       for c in range(8)):
                break
        else:
            fixed = [8] * 3 + [label[v][1] if v in label else -1 for v in range(11)]
            supports = [
                (7 ^ (1 << i)) | sum(1 << (v + 3) for v in side)
                for i, side in enumerate(high_support)
            ]
            yield adj, fixed, supports


def main():
    results = {}
    totals = Counter()
    for g in range(3):
        stats = Counter(profiles=0, graphs=0, terminal=0, incidence=0, survives=0)
        minimum = None
        for choices, fixed in support_profiles(g):
            stats["profiles"] += 1
            for adj, low_degrees, supports in projections(choices, fixed):
                stats["graphs"] += 1
                projection = Projection(adj, low_degrees, supports)
                for c in projection.labels():
                    outcome, weighted = projection.classify(c)
                    stats[outcome] += 1
                    if outcome != "terminal":
                        minimum = weighted if minimum is None else min(minimum, weighted)
        results[g] = {**stats, "minimum_weighted": minimum}
        totals.update(stats)
    print(json.dumps(results, indent=2))
    expected = Counter(profiles=187, graphs=37, terminal=570, incidence=616, survives=0)
    if totals != expected:
        raise SystemExit(f"Unexpected census: {dict(totals)}")


if __name__ == "__main__":
    main()
