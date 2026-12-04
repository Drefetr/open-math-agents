"""Five distinct singleton mates at independence twelve and degree ten."""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random
from time import perf_counter

import Order67FourteenHighMaxTenFiveSpokesFiveSingletons as base


MARK_CHOICES = {
    k: tuple(base.mask(group) for group in combinations(base.LEAVES, k))
    for k in range(6)
}


class Projection(base.HighProjection):
    def __init__(self, adjacency, caps, maxima=None):
        self.maxima = None if maxima is None else frozenset(maxima)
        super().__init__(
            adjacency, 12, isolate_count=0, upper_lows=caps + base.MARK_LOWS
        )

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source == -1:
            return tuple(
                row for row in rows if self.maxima is None or row.support in self.maxima
            )
        if source is None:
            return rows
        return tuple(
            row
            for row in rows
            if base.required_rank(source, self.degrees[source], low, row.n, row.support)
        )


def cycle_profile(perm):
    unseen = set(range(len(perm)))
    sizes = []
    while unseen:
        x = next(iter(unseen))
        size = 0
        while x in unseen:
            unseen.remove(x)
            x = perm[x]
            size += 1
        sizes.append(size)
    return tuple(sorted(sizes))


@cache
def fixed_placements(cycles):
    polynomial = [1] + [0] * 5
    for length in cycles:
        for n in range(5, length - 1, -1):
            polynomial[n] += polynomial[n - length]
    return polynomial[5]


def placements(graph):
    if not any(graph):
        return ((1,) * 5 + (0,) * 4,)
    group = tuple(base.automorphisms(graph))
    representatives = []
    seen = set()
    for marks in combinations(range(9), 5):
        support = base.mask(marks)
        if support in seen:
            continue
        representatives.append(tuple(int(bool(support & (1 << x))) for x in range(9)))
        seen.update(base.mask(perm[x] for x in marks) for perm in group)
    assert len(seen) == 126
    assert len(representatives) * len(group) == sum(
        fixed_placements(cycle_profile(p)) for p in group
    )
    return tuple(representatives)


@cache
def global_supports(graph):
    return tuple(
        (s, tuple(base.vertices(s)), tuple(base.vertices(base.W ^ s)))
        for s in base.independent_masks(graph, base.W)
        if s
    )


def maximum_rows(graph, adjacency, degrees, caps):
    params = base.support_labels(adjacency, caps, degrees, global_supports(graph))
    for outside_support, w, outside, barred, deficit, grade in params:
        for k, choices in MARK_CHOICES.items():
            bound = 3 * k - 6 + barred.bit_count() - deficit
            if bound < 0 or grade - 5 * w + 4 * k < 24:
                continue
            for marks in choices:
                if marks & barred:
                    continue
                support = outside_support | marks
                if support.bit_count() > 12:
                    continue
                shortage = sum(
                    max(0, 2 - (adjacency[x] & support).bit_count()) for x in outside
                )
                if shortage <= bound:
                    yield support, bound - shortage


def snapshot(graph, adj, degrees, caps):
    params = base.support_labels(adj, caps, degrees, base.geometry_supports(graph))
    cuts = tuple(base.terminal_cuts(adj, params))
    leaf_rows = {x: tuple(base.terminal_rows(adj, cuts, x)) for x in base.LEAVES}
    return cuts, leaf_rows


def good_bits(degrees, caps):
    return base.MARKS | base.mask(
        x
        for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
        if (h + c, c) in base.GOOD_TYPES
    )


def has_ten(degrees, caps):
    return any(h + c == 10 for h, c in zip(degrees, caps, strict=True))


def clip_t(graph, adj, degrees, caps, cuts, leaf_rows):
    removed = []
    while True:
        impossible = {
            x
            for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
            if (h, c) == (3, 7)
            and not any(base.terminal_rows(adj, cuts, x, t_source=True))
        }
        if not impossible:
            return caps, leaf_rows, removed
        removed.append(sorted(impossible))
        caps = tuple(6 if x in impossible else c for x, c in enumerate(caps))
        if not has_ten(degrees, caps):
            return caps, {}, removed
        cuts, leaf_rows = snapshot(graph, adj, degrees, caps)


def check_exact(graph, daughters, adj, degrees, caps, maxima):
    shape = Projection(adj, caps, maxima)
    initial = tuple(
        tuple(range(max(0, 6 - h), c + 1)) for h, c in zip(degrees, caps, strict=True)
    )
    domains = base.tight_domains(shape, initial, base.MARK_LOWS, base.LEAVES)
    stats = Counter()
    joint = []
    if not domains or not has_ten(degrees, tuple(map(max, domains))):
        return stats, joint
    stats["refined"] = 1
    for label in base.supported_labels(shape, degrees, domains, base.LEAVES):
        if not has_ten(degrees, label):
            continue
        stats["exact labels"] += 1
        record = (graph, daughters, 0, 0, label)
        lows = label + base.MARK_LOWS

        def row_filter(source, row):
            if source == -1:
                return row.support in maxima
            return base.required_rank(
                source, adj[source].bit_count(), lows[source], row.order, row.support
            )

        accepted, _, high_stats = base.overlap_search(
            record,
            independence=12,
            row_filter=row_filter,
            low_good_types=base.GOOD_TYPES,
        )
        if not accepted:
            continue
        stats["exact joint"] += 1
        covered, required, details = base.overlap_search(
            record,
            independence=12,
            coverage=True,
            row_filter=row_filter,
            low_good_types=base.GOOD_TYPES,
        )
        joint.append(
            {
                "labels": label,
                "coverage": covered,
                "required pairs": required,
                "high search": high_stats,
                "coverage search": details,
            }
        )
        if covered:
            stats["compatible coverage"] += 1
            break
        stats["coverage rejected"] += 1
    return stats, joint


def clear_projection():
    Projection.patterns.cache_clear()
    base.HighProjection.patterns.cache_clear()


def audit_case(graph, daughters, caps=None):
    adj = base.explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adj[: base.SIZE])
    if caps is None:
        caps = tuple(min(7, 10 - h) for h in degrees)
    shape = Projection(adj, caps)
    lows = caps + base.MARK_LOWS
    sums = shape.sums(lows)
    direct = dict(maximum_rows(graph, adj, degrees, caps))
    generic = {
        row.support: row.low_excess for row in base.rows_for(shape, -1, lows, sums)
    }
    assert direct == generic, (graph, daughters, caps)
    counts = Counter({"audit shapes": 1, "audit maxima": len(direct)})
    for support in direct:
        counts[f"max-W{(support & base.W).bit_count()}"] += 1
        counts[f"max-V{(support & base.MARKS).bit_count()}"] += 1
        width = support.bit_count()
        grade = sum(shape.degrees[x] + lows[x] for x in base.vertices(support))
        e = sum(
            max(0, (adj[x] & support).bit_count() - 2)
            for x in base.vertices(base.FULL ^ support)
        )
        assert direct[support] == 5 * (12 - width) + grade - e - 84
    cuts, leaf_rows = snapshot(graph, adj, degrees, caps)
    rows = {
        x: tuple(base.terminal_rows(adj, cuts, x, t_source=True))
        for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
        if (h, c) == (3, 7)
    } | leaf_rows
    for source, expected in rows.items():
        observed = base.rows_for(shape, source, lows, sums)
        assert {(s, n, e, m) for s, n, _, e, m in expected} == {
            (row.support, row.order, row.low_excess, row.slots) for row in observed
        }, (graph, daughters, caps, source)
        if source in base.LEAVES:
            counts.update(f"leaf{n}" for _, n, _, _, _ in expected)
        else:
            counts.update(f"T{(s & base.W).bit_count()}" for s, _, _, _, _ in expected)
    clear_projection()
    return counts


def audit():
    def build(edges):
        graph = [0] * 9
        for x, y in edges:
            graph[x] |= 1 << y
            graph[y] |= 1 << x
        return tuple(graph)

    rng = Random(6750)
    counts = Counter()
    for i in range(48):
        graph = build(
            (a, b)
            for a in range(4)
            for b in range(4, 9)
            if rng.random() < (1 + i % 7) / 8
        )
        selected = frozenset(rng.sample(range(9), 5))
        daughters = tuple(int(x in selected) for x in range(9))
        counts.update(audit_case(graph, daughters))
    targets = (
        ((5, 0), (5, 1), (5, 2), (5, 7), (6, 0), (6, 3), (6, 4), (6, 8)),
        ((0, 3), (0, 6), (1, 3), (1, 7), (2, 4), (2, 8), (5, 6), (5, 7), (5, 8)),
        ((1, 0), (1, 7), (2, 0), (2, 8), (5, 3), (5, 7), (6, 4), (6, 8)),
        ((5, 0), (5, 1)),
        (),
    )
    for edges in targets:
        counts.update(audit_case(build(edges), (1,) * 5 + (0,) * 4))
    assert all(
        counts[k]
        for k in ("T2", "T3", "T4", "leaf11", "leaf12", "max-W1", "max-V2", "max-V3")
    ), counts
    return counts


def read_atlas(path):
    graphs = []
    for index, line in enumerate(path.read_text(encoding="utf-8").splitlines()):
        record = json.loads(line)
        graph = tuple(record["graph"])
        assert record["atlas index"] == index and len(graph) == 9
        for x, row in enumerate(graph):
            assert 0 <= row < 1 << 9 and not row & (1 << x)
            assert all(
                graph[y] & (1 << x) and not row & graph[y] for y in base.vertices(row)
            )
        graphs.append(graph)
    assert len(graphs) == len(set(graphs)) == 1897 and graphs == sorted(graphs)
    return tuple(graphs)


def replay(output, audit_output, atlas_file, chatter):
    start = perf_counter()
    counts = Counter()
    audit_counts = audit()
    audit_output.write_text(json.dumps(audit_counts, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"initial audit": audit_counts}), flush=True)
    atlas = (
        read_atlas(atlas_file) if atlas_file else base.triangle_free_atlas(base.SIZE)
    )
    assert len(atlas) == 1897
    with output.open("w", encoding="utf-8") as out:
        for index, graph in enumerate(atlas):
            counts["atlas graphs"] += 1
            for daughters in placements(graph):
                counts["geometry"] += 1
                adj = base.explicit_adjacency(graph, daughters, 0)
                degrees = tuple(row.bit_count() for row in adj[: base.SIZE])
                caps = tuple(min(7, 10 - h) for h in degrees)
                if not has_ten(degrees, caps):
                    continue
                counts["possible grade ten"] += 1
                cuts, leaf_rows = snapshot(graph, adj, degrees, caps)
                if not all(leaf_rows.values()):
                    continue
                counts["all initial leaves"] += 1
                caps, leaf_rows, deletions = clip_t(
                    graph, adj, degrees, caps, cuts, leaf_rows
                )
                if not has_ten(degrees, caps):
                    counts["no grade ten after clip"] += 1
                    continue
                if not all(leaf_rows.values()):
                    counts["missing leaf after clip"] += 1
                    continue
                counts["all clipped leaves"] += 1
                good = good_bits(degrees, caps)
                if not base.has_high_family(leaf_rows, good):
                    continue
                counts["joint clipped leaves"] += 1
                maxima = dict(maximum_rows(graph, adj, degrees, caps))
                if not maxima:
                    continue
                counts["supports maximum"] += 1
                upper = leaf_rows | {
                    14: tuple((s, 12, 0, e, 0) for s, e in maxima.items())
                }
                if not base.has_high_family(upper, good):
                    continue
                counts["joint upper family"] += 1
                stats, joint = check_exact(
                    graph, daughters, adj, degrees, caps, frozenset(maxima)
                )
                counts.update(stats)
                result = {
                    "atlas index": index,
                    "W": graph,
                    "daughters": daughters,
                    "caps": caps,
                    "T deletions": deletions,
                    "maximum options": len(maxima),
                    "exact counts": stats,
                    "joint labels": joint,
                }
                print(json.dumps(result), file=out, flush=True)
                clear_projection()
                if joint:
                    print(json.dumps(result), flush=True)
                if stats["compatible coverage"]:
                    print(
                        json.dumps(
                            {
                                "partial counts": counts,
                                "seconds": round(perf_counter() - start, 3),
                            }
                        ),
                        flush=True,
                    )
                    return False
            if (index + 1) % chatter == 0:
                print(
                    json.dumps(
                        {
                            "checkpoint": index + 1,
                            "counts": counts,
                            "seconds": round(perf_counter() - start, 3),
                        }
                    ),
                    file=out,
                    flush=True,
                )
                print(
                    index + 1,
                    dict(counts),
                    round(perf_counter() - start, 3),
                    flush=True,
                )
        assert (
            counts["geometry"],
            counts["possible grade ten"],
            counts["all initial leaves"],
        ) == (123812, 123718, 16232)
        final = {"counts": counts, "seconds": round(perf_counter() - start, 3)}
        print(json.dumps(final), file=out, flush=True)
        print(json.dumps(final), flush=True)
        return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--audit-output", type=Path, required=True)
    parser.add_argument(
        "--atlas", type=Path, help="Optional JSONL from the isolated double-mate replay"
    )
    parser.add_argument("--chatter", type=int, default=100)
    args = parser.parse_args()
    return 0 if replay(args.output, args.audit_output, args.atlas, args.chatter) else 1


if __name__ == "__main__":
    raise SystemExit(main())
