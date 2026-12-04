"""Five unpaired leaves at independence twelve, with a repeated mate."""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from time import perf_counter

import Order67FourteenHighMaxTenFiveSpokesTwoOneOneOne as one
import Order67FourteenHighMaxTenFiveSpokesTwoTwoOne as two
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67TerminalScreen import independent_masks, vertices


MARK_CHOICES = {
    k: tuple(two.mask(group) for group in combinations(two.LEAVES, k))
    for k in (1, 3, 4, 5)
}
CENTERED_RANKS = {2: ((12, 5),), 3: ((12, 4),), 4: ((11, 1), (12, 3))}
FULL = (1 << 14) - 1


class Projection(two.HighProjection):
    def __init__(self, adjacency, caps, root_order, root_support):
        self.root_order = root_order
        self.root_support = root_support
        super().__init__(
            adjacency, 12, isolate_count=0, upper_lows=caps + two.MARK_LOWS
        )

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None or source == -1:
            return rows
        return tuple(row for row in rows if self.rank(source, low, row.n, row.support))

    def rank(self, source, low, order, support):
        return two.rank_allowed(
            source,
            self.degrees[source],
            low,
            order,
            support,
            self.root_order,
            self.root_support,
        )


def local_rows(graph, adjacency, degrees, caps, root_order, root_support):
    forced_t = tuple(x for x in range(4) if (degrees[x], caps[x]) == (3, 7))
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    cuts = []
    for support in independent_masks(graph, two.W):
        width = support.bit_count()
        if width not in CENTERED_RANKS:
            continue
        chosen = tuple(vertices(support))
        barred = 0
        for x in chosen:
            barred |= adjacency[x] & two.MARKS
        grade_w = sum(grades[x] for x in chosen)
        deficit = sum(8 - caps[x] for x in chosen)
        for order, k in CENTERED_RANKS[width]:
            grade = grade_w + 9 * k
            if grade < (49 if order == 11 else 63):
                continue
            for marks in MARK_CHOICES[k]:
                if marks & barred:
                    continue
                high = support | marks
                crossings = tuple(
                    (adjacency[x] & high).bit_count() for x in vertices(FULL ^ high)
                )
                charge = deficit + sum(max(0, 2 - q) for q in crossings)
                excess = sum(max(0, q - 2) for q in crossings)
                cuts.append((high, order, grade, charge, excess))
    return two.upper_rows(adjacency, cuts, forced_t, root_order, root_support)


def good_bits(degrees, caps):
    return two.MARKS | two.mask(
        x
        for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
        if (h + c, c) in two.GOOD_TYPES
    )


def independent_key(graph, colors):
    groups = tuple(
        tuple(i for i, c in enumerate(colors) if c == color)
        for color in sorted(set(colors))
    )
    return min(
        tuple(
            sum(1 << j for j, y in enumerate(order) if graph[x] & (1 << y))
            for x in order
        )
        for groups_ordered in product(*(tuple(permutations(group)) for group in groups))
        for order in (sum(groups_ordered, ()),)
    )


def audit_roots(shape, degrees, caps, top_sums, local, root_support, root_order):
    lows = caps + two.MARK_LOWS
    generic = {
        row.support: row.low_excess for row in rows_for(shape, -1, lows, top_sums)
    }
    grade_vec = tuple(h + c for h, c in zip(shape.degrees, lows, strict=True))
    direct = {}
    for support in independent_masks(shape.adj, FULL):
        t = support.bit_count()
        if not 5 <= t <= 12:
            continue
        chosen = tuple(vertices(support))
        omitted_crossings = tuple(
            (shape.adj[x] & support).bit_count() for x in vertices(FULL ^ support)
        )
        excess = sum(max(0, q - 2) for q in omitted_crossings)
        shortage = sum(max(0, 2 - q) for q in omitted_crossings)
        deficit = sum(8 - lows[x] for x in chosen)
        raw = 5 * (12 - t) + sum(grade_vec[x] for x in chosen) - excess - 84
        assert raw == t + 4 - deficit - shortage
        if raw >= 0:
            direct[support] = raw
    assert generic == direct
    for i, rows in local.items():
        actual = rows_for(shape, i, lows, top_sums)
        assert {(s, n, e, m) for s, n, _, e, m in rows} == {
            (r.support, r.order, r.low_excess, r.slots) for r in actual
        }
    if any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
        excess = sum(
            max(0, (shape.adj[x] & root_support).bit_count() - 2) for x in range(4, 9)
        )
        short = sum(
            max(0, 2 - (shape.adj[x] & root_support).bit_count()) for x in range(4, 9)
        )
        grade = sum(grade_vec[i] for i in vertices(root_support))
        if root_order == 11:
            assert grade == 49 and excess == 0 and len(local[two.ROOT_SOURCE]) == 1
        else:
            assert grade - 63 - excess == 1 - sum(7 - c for c in caps[:4]) - short
            assert len(local[two.ROOT_SOURCE]) == 1
    return len(generic), sum(len(rows) for rows in local.values())


def exact(shape, graph, daughters, degrees, caps, run_coverage):
    domains = tuple(
        (caps[i],) if i < 4 else tuple(range(max(0, 6 - h), caps[i] + 1))
        for i, h in enumerate(degrees)
    )
    domains = two.tight_domains(shape, domains, two.MARK_LOWS, two.LEAVES)
    counts = Counter()
    if not domains or not any(
        h + max(domain) == 10 for h, domain in zip(degrees, domains, strict=True)
    ):
        return counts, None
    counts["refined"] = 1
    for label in two.supported_labels(shape, degrees, domains, two.LEAVES):
        if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
            continue
        counts["exact labels"] += 1
        lows = label + two.MARK_LOWS
        item = (graph, daughters, 0, 0, label)

        def rank(source, row):
            return source == -1 or shape.rank(
                source, lows[source], row.order, row.support
            )

        accepted, _, stats = overlap_search(
            item, independence=12, row_filter=rank, low_good_types=two.GOOD_TYPES
        )
        if not accepted:
            continue
        counts["exact joint"] += 1
        if run_coverage:
            covered, required, cover_stats = overlap_search(
                item,
                independence=12,
                coverage=True,
                row_filter=rank,
                low_good_types=two.GOOD_TYPES,
            )
            if not covered:
                counts["common low rejected"] += 1
                continue
        else:
            required, cover_stats = None, None
        return counts, {
            "label": label,
            "overlap search": stats,
            "required low pairs": required,
            "coverage search": cover_stats,
        }
    return counts, None


def profile(module, spec, out, *, audit_size, run_coverage, chatter):
    name, order, daughters, marks, six, short = spec
    root_support = module.ROOT_W | two.mask(marks)
    colors = tuple(
        (d, i < 4, i == 0, i == six, module is one and order == 11 and i == 4)
        for i, d in enumerate(daughters)
    )
    counts = Counter()
    keys = set()
    start = perf_counter()
    for index, (graph, fixed) in enumerate(
        module.rooted_geometries(order, daughters, six, short, counts)
    ):
        degrees, caps = two.caps_for(graph, daughters, fixed)
        adjacency = two.explicit_adjacency(graph, daughters, 0)
        audit = audit_size < 0 or index < audit_size
        if audit:
            key = independent_key(graph, colors)
            assert key not in keys
            keys.add(key)
        if audit or max(h + c for h, c in zip(degrees, caps, strict=True)) == 10:
            local = local_rows(graph, adjacency, degrees, caps, order, root_support)
            if audit:
                shape = Projection(adjacency, caps, order, root_support)
                counts["direct audit"] += 1
                m, r = audit_roots(
                    shape,
                    degrees,
                    caps,
                    shape.sums(caps + two.MARK_LOWS),
                    local,
                    root_support,
                    order,
                )
                counts["audited maximum rows"] += m
                counts["audited centered rows"] += r
                Projection.patterns.cache_clear()
                two.HighProjection.patterns.cache_clear()
        if max(h + c for h, c in zip(degrees, caps, strict=True)) < 10:
            continue
        counts["grade ten possible"] += 1
        if not all(local[x] for x in two.LEAVES):
            continue
        counts["every leaf supported"] += 1
        if not all(local.values()):
            continue
        counts["forced T supported"] += 1
        if not two.has_high_family(local, good_bits(degrees, caps)):
            continue
        counts["upper centered family"] += 1
        shape = Projection(adjacency, caps, order, root_support)
        maxima = {
            r.support: r.low_excess
            for r in rows_for(
                shape, -1, caps + two.MARK_LOWS, shape.sums(caps + two.MARK_LOWS)
            )
        }
        if not maxima:
            counts["no upper max"] += 1
            result, witness = Counter(), None
        else:
            counts["upper maximum possible"] += 1
            global_local = local | {
                14: tuple((s, 12, 0, e, 0) for s, e in maxima.items())
            }
            if two.has_high_family(global_local, good_bits(degrees, caps)):
                counts["upper maximum family"] += 1
                result, witness = exact(
                    shape, graph, daughters, degrees, caps, run_coverage
                )
            else:
                result, witness = Counter(), None
        counts.update(result)
        print(
            json.dumps(
                {
                    "profile": name,
                    "index": index,
                    "graph": graph,
                    "daughters": daughters,
                    "caps": caps,
                    "root order": order,
                    "root support": root_support,
                    "maximum count": len(maxima),
                    "local counts": result,
                    "witness": witness,
                }
            ),
            file=out,
            flush=True,
        )
        Projection.patterns.cache_clear()
        two.HighProjection.patterns.cache_clear()
        if witness is not None:
            print(
                json.dumps(
                    {
                        "profile": name,
                        "index": index,
                        "witness": witness,
                        "counts": counts,
                    }
                ),
                flush=True,
            )
            return False
        if chatter and counts["upper centered family"] % chatter == 0:
            print(
                name, index, dict(counts), round(perf_counter() - start, 2), flush=True
            )
    assert tuple(counts[k] for k in two.TOP_STAGES[:5]) == module.EXPECTED_TOP[name][:5]
    print(
        json.dumps(
            {
                "profile": name,
                "counts": counts,
                "seconds": round(perf_counter() - start, 3),
            }
        ),
        file=out,
        flush=True,
    )
    print(
        json.dumps(
            {
                "profile": name,
                "counts": counts,
                "seconds": round(perf_counter() - start, 3),
            }
        ),
        flush=True,
    )
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--partition", choices=("221", "2111"), required=True)
    parser.add_argument("--rank", choices=("XI", "XII"), required=True)
    parser.add_argument("--profile", action="append")
    parser.add_argument("--audit-size", type=int, default=8)
    parser.add_argument("--coverage", action="store_true")
    parser.add_argument("--chatter", type=int, default=100)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    module = two if args.partition == "221" else one
    order = 11 if args.rank == "XI" else 12
    selected = tuple(
        spec
        for spec in module.SPECS
        if spec[1] == order and (not args.profile or spec[0] in args.profile)
    )
    assert selected
    with args.output.open("w", encoding="utf-8") as out:
        for spec in selected:
            if not profile(
                module,
                spec,
                out,
                audit_size=args.audit_size,
                run_coverage=args.coverage,
                chatter=args.chatter,
            ):
                return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
