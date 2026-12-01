"""Replay the exactly-three-X, no-Y exclusion at order 67 and fourteen highs.

The manuscript supplies the saturated X cuts and the necessary local-terminal
and incidence inequalities. The replay searches bare high graphs and low
degrees. It deliberately leaves the ordinary graph and the individual low
edges unspecified.
"""

from collections import Counter
from itertools import combinations, product
import json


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

    def search(on, off):
        while True:
            force_on, force_off = on, off
            for mask, want in rows:
                have = (mask & on).bit_count()
                undecided = mask & ~(on | off)
                rest = undecided.bit_count()
                if want < have or want > have + rest:
                    return
                if want == have:
                    force_off |= undecided
                elif want == have + rest:
                    force_on |= undecided
            for triple in triangles:
                have = (triple & on).bit_count()
                if have == 3:
                    return
                if have == 2:
                    force_off |= triple & ~on
            if force_on & force_off:
                return
            if (force_on, force_off) == (on, off):
                break
            on, off = force_on, force_off

        undecided = all_edges & ~(on | off)
        if undecided:
            branch = min((mask & undecided for mask, _ in rows if mask & undecided),
                         key=int.bit_count, default=undecided)
            edge = branch & -branch
            yield from search(on, off | edge)
            yield from search(on | edge, off)
            return

        adj = [0] * 14
        for i, pair in enumerate(MATE_PAIRS):
            for v in pair:
                adj[i] |= 1 << (v + 3)
                adj[v + 3] |= 1 << i
        edges = on
        while edges:
            bit = edges & -edges
            a, b = available[bit.bit_length() - 1]
            adj[a + 3] |= 1 << (b + 3)
            adj[b + 3] |= 1 << (a + 3)
            edges ^= bit
        for v in K:
            if v in label:
                continue
            h = adj[v + 3].bit_count()
            if not any(6 <= h + c <= 11 and h + 2 * c <= 17 and (h + c != 11 or c >= 5)
                       for c in range(8)):
                return

        fixed = [8] * 3 + [label[v][1] if v in label else -1 for v in range(11)]
        supports = [
            (7 ^ (1 << i)) | sum(1 << (v + 3) for v in side)
            for i, side in enumerate(high_support)
        ]
        yield adj, fixed, supports

    yield from search(0, 0)


SIZE = 14
ALL = (1 << SIZE) - 1
FLOOR = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95}


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independent_masks(adj, left=ALL, support=0):
    if not left:
        yield support
        return
    bit = left & -left
    v = bit.bit_length() - 1
    other = left ^ bit
    yield from independent_masks(adj, other, support)
    yield from independent_masks(adj, other & ~adj[v], support | bit)


class Projection:
    def __init__(self, adj, fixed, x_supports):
        self.adj = adj
        self.fixed = fixed
        self.x_supports = x_supports
        self.h = [row.bit_count() for row in self.adj]
        self.rows = []
        self.mark_rows = [[] for _ in self.adj]
        for support in independent_masks(self.adj):
            t = support.bit_count()
            if t > 13:
                continue
            chosen = tuple(vertices(support))
            cross = tuple((row & support).bit_count() for row in self.adj)
            outside = tuple(vertices(ALL ^ support))
            excess = sum(max(0, cross[v] - 2) for v in outside)
            shortage = sum(max(0, 2 - cross[v]) for v in outside)
            pure_cost = 4 * (support & 7).bit_count()
            self.rows.append((t, support, chosen, pure_cost))
            for mark in outside:
                kept = cross[mark]
                lost = self.h[mark] - kept
                off_excess = excess - max(0, kept - 2)
                off_shortage = shortage - max(0, 2 - kept)
                self.mark_rows[mark].append((len(self.rows) - 1, kept, lost, off_excess, off_shortage))

    def labels(self):
        domains = []
        for h, fixed in zip(self.h, self.fixed):
            if fixed >= 0:
                domains.append((fixed,))
            else:
                domains.append(tuple(c for c in range(8) if 6 <= h + c <= 11
                                     and h + 2 * c <= 17 and (h + c != 11 or c >= 5)))
        yield from product(*domains)


    def classify(self, c):
        b = [h + lows for h, lows in zip(self.h, c)]
        grades = [sum(b[v] for v in chosen) for _, _, chosen, _ in self.rows]
        deficits = [sum(8 - c[v] for v in chosen) for _, _, chosen, _ in self.rows]
        exclusive = 0
        for v, grade in enumerate(b):
            if grade < 7:
                continue
            bounds = self.exclusive_bounds(v, b, c, grades, deficits)
            required = min(bounds, default=None)
            if required is None:
                return "terminal", 0
            exclusive += required
        weighted = sum(c) + 4 * exclusive
        return ("incidence" if weighted > 265 else "survives"), weighted

    def exclusive_bounds(self, mark, b, c, grades, deficits):
        h = self.h[mark]
        for index, kept, lost, off_excess, off_shortage in self.mark_rows[mark]:
            t, support, _, pure_cost = self.rows[index]
            if mark < 3:
                orders = (12,) if support == self.x_supports[mark] else ()
            else:
                orders = range(max(9, b[mark] + lost, t), 14)
            for n in orders:
                moves = n - b[mark]
                if t > h + 2 * moves - lost:
                    continue
                retained = max(0, c[mark] - moves + lost)
                if t + retained > n:
                    continue
                excess = off_excess + max(0, kept + retained - 2)
                floor = FLOOR[n]
                low_slack = min(grades[index] + 5 * (n - t) - excess - floor,
                                17 * n - 134 - pure_cost - excess)
                cap = 5 * n + 28 + t - retained - deficits[index] - floor
                if low_slack >= 0 and cap >= off_shortage:
                    yield max(0, retained - min(cap, low_slack + off_shortage))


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
