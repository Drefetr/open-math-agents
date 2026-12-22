"""Conditional prefilter when all four leaf rows have four selected nonmarks."""

import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from time import perf_counter

import Order67FourteenHighMaxTenFourSpokesDistinctMates as base
from Order67TerminalScreen import vertices


def can_coexist(rows, fixed_good):
    def search(remaining, chosen):
        if not remaining:
            return True
        for support, allowance in remaining[0]:
            if all(
                (support & other & fixed_good).bit_count()
                <= 1 + min(allowance, other_allowance)
                for other, other_allowance in chosen
            ):
                if search(remaining[1:], (*chosen, (support, allowance))):
                    return True
        return False

    return search(tuple(sorted(rows, key=len)), ())


def cut_has_leaf_family(cut, mates, types):
    daughters = tuple(int(i in mates) for i in range(10))
    unattached = tuple(i for i in range(10) if i not in mates)
    high_floor = tuple(
        row.bit_count() + d for row, d in zip(cut, daughters, strict=True)
    )
    spoke_cap = tuple(c for _, c in types) + tuple(
        min(7, 10 - h) for h in high_floor[4:]
    )
    grade_cap = tuple(h + c for h, c in types) + (10,) * 6
    known = (1 << len(types)) - 1
    fixed_good = base.mask(
        i for i, (h, c) in enumerate(types) if (h + c, c) in ((9, 7), (10, 6), (10, 7))
    )
    options = []
    for mate in mates:
        rows = []
        candidates = ((1, 2, 3),) if mate == 0 else combinations(unattached, 3)
        for triple in candidates:
            chosen = (*triple, mate)
            support = base.mask(chosen)
            if any(cut[i] & support for i in chosen):
                continue
            deficit = sum(8 - spoke_cap[i] for i in chosen)
            if deficit > 6:
                continue
            shortage = 0
            excess = 0
            for i in vertices(base.W ^ support):
                crossings = (cut[i] & support).bit_count() + daughters[i]
                excess += max(0, crossings - 2)
                if known & (1 << i):
                    shortage += max(0, 2 - crossings)
            allowance = sum(grade_cap[i] for i in chosen) - 36 - excess
            if deficit + shortage <= 6 and allowance >= 0:
                rows.append((support, allowance))
        if not rows:
            return False
        options.append(rows)
    return can_coexist(options, fixed_good)


def candidate_cuts(counts, *, start=0, stop=0):
    cut_keys = set()
    for profile, (order, mates, chosen_marks, types, shortage, excess) in enumerate(
        base.specs("xii7w4")
    ):
        if profile < start or stop and profile >= stop:
            continue
        assert (
            order == 12 and len(types) == 4 and len(chosen_marks) == 3 and mates[0] == 0
        )
        counts["root types"] += 1
        daughters = tuple(int(i in mates) for i in range(10))
        mark_crossings = tuple(
            int(i in mates and 10 + mates.index(i) in chosen_marks) for i in range(10)
        )
        left = tuple(h - daughters[i] for i, (h, _) in enumerate(types))
        fixed = tuple(c for _, c in types)
        colors = tuple(
            (i == 0, daughters[i], mark_crossings[i], fixed[i] if i < 4 else 0)
            for i in range(10)
        )
        for right in base.column_vectors(
            4, daughters, mark_crossings, sum(left), shortage, excess
        ):
            for cut in base.cut_graphs(left, right):
                counts["labeled cuts"] += 1
                key = base.canonical(cut, labels=colors)
                if key in cut_keys:
                    continue
                cut_keys.add(key)
                counts["cut classes"] += 1
                if not cut_has_leaf_family(cut, mates, types):
                    continue
                counts["possible leaf family"] += 1
                if not base.cut_rows_possible(cut, daughters, types):
                    continue
                counts["also pass fixed T and leaf rank screen"] += 1
                yield (
                    profile,
                    cut,
                    daughters,
                    fixed,
                    colors,
                    15 | base.mask(chosen_marks),
                )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=0)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    counts = Counter()
    started = perf_counter()
    with args.output.open("w", encoding="utf-8") as output:
        for profile, cut, daughters, fixed, colors, root in candidate_cuts(
            counts, start=args.start, stop=args.stop
        ):
            item = {
                "profile": profile,
                "cut": cut,
                "daughters": daughters,
                "fixed": fixed,
                "colors": colors,
                "root": root,
            }
            print(json.dumps(item), file=output, flush=True)
        report = {"counts": counts, "seconds": round(perf_counter() - started, 3)}
        print(json.dumps(report), file=output, flush=True)
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    main()
