"""Count and screen z-centered XI cuts for a bare pair and one daughter."""

import argparse
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path


W = (1 << 11) - 1
COLUMN = tuple(i for i in range(16) if i.bit_count() <= 2)


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def cuts():
    typed = []
    for d_a in range(4):
        for d in combinations_with_replacement(range(4), 3):
            if d_a + sum(d) <= 3:
                typed.append((d_a, *d))
    cut_types = {(2 + d[0], *(3 + x for x in d[1:])): d for d in typed}
    for columns in combinations_with_replacement(COLUMN, 7):
        degrees = tuple(sum(bool(c & 1 << i) for c in columns) for i in range(4))
        if degrees in cut_types:
            yield cut_types[degrees], columns


def completions(columns):
    graph = [0] * 11
    for j, column in enumerate(columns, 4):
        graph[j] = column
        for i in indices(column):
            graph[i] |= 1 << j
    pairs = tuple(
        (i, j) for i, j in combinations(range(4, 11), 2) if not graph[i] & graph[j]
    )
    for bits in range(1 << len(pairs)):
        filled = graph.copy()
        for i, j in (pairs[k] for k in indices(bits)):
            if filled[i] & filled[j]:
                break
            filled[i] |= 1 << j
            filled[j] |= 1 << i
        else:
            yield tuple(filled)


def upper(g, d):
    degrees = (g[0].bit_count() + 1, *(row.bit_count() for row in g[1:]))
    c = [min(7, 10 - h) for h in degrees]
    c[:4] = [7 - deficit for deficit in d]
    for i in indices(g[0]):
        if degrees[i] == 3:
            c[i] = min(c[i], 6)
    return degrees, tuple(c)


def count_t(degrees, caps):
    return sum((h, c) == (3, 7) for h, c in zip(degrees, caps, strict=True))


def t_options(g, h, caps, source):
    old = g[source]
    assert old.bit_count() == 3 - (source == 0) and not old & 1
    eligible = sum(1 << i for i in range(1, 11) if caps[i] == 7 and i != source)
    if old & ~eligible:
        return ()
    blocked = old
    for i in indices(old):
        blocked |= g[i]
    result = []
    for entrants in combinations(indices(eligible & ~blocked), 5 - old.bit_count()):
        entrant_mask = sum(1 << i for i in entrants)
        if any(g[i] & entrant_mask for i in entrants):
            continue
        support = old | entrant_mask
        if sum(h[q] for q in indices(support)) < 12:
            continue
        omitted = W & ~(support | 1 << source)
        if any((g[q] & support).bit_count() + (q == 0) < 2 for q in indices(omitted)):
            continue
        result.append(support)
    return tuple(result)


def clip(g, d, use_t_minimum):
    h, caps = upper(g, d)
    threshold = 4 + (d[0] == 0) if use_t_minimum else 1
    while count_t(h, caps) >= threshold:
        ts = tuple(i for i in range(11) if (h[i], caps[i]) == (3, 7))
        rows = {i: t_options(g, h, caps, i) for i in ts}
        missing = tuple(i for i in ts if not rows[i])
        if not missing:
            return h, caps, rows
        if any(i < 4 for i in missing):
            return None
        caps = tuple(6 if i in missing else caps[i] for i in range(11))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--screen", action="store_true")
    parser.add_argument("--ignore-t-minimum", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    counts = Counter()
    by_type = {}
    survivors = []
    for deficits, columns in cuts():
        counts["cuts"] += 1
        stats = by_type.setdefault(str(deficits), Counter())
        stats["cuts"] += 1
        choices = sum(not (i & j) for i, j in combinations(columns, 2))
        stats["completion subsets"] += 1 << choices
        stats["max optional edges"] = max(stats["max optional edges"], choices)
        if not args.screen:
            continue
        for g in completions(columns):
            stats["triangle-free completions"] += 1
            h, initial = upper(g, deficits)
            if count_t(h, initial) < (
                1 if args.ignore_t_minimum else 4 + (deficits[0] == 0)
            ):
                continue
            stats["enough possible T"] += 1
            remaining = clip(g, deficits, not args.ignore_t_minimum)
            if remaining is None:
                continue
            stats["upper T rows"] += 1
            h, caps, rows = remaining
            survivors.append(
                {
                    "deficits": deficits,
                    "columns": columns,
                    "graph": g,
                    "upper lows": caps,
                    "upper T rows": rows,
                }
            )
    for stats in by_type.values():
        counts.update(
            {
                key: value
                for key, value in stats.items()
                if key not in {"cuts", "max optional edges"}
            }
        )
    report = {
        "counts": dict(counts),
        "by deficits": by_type,
        "upper survivors": survivors,
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "counts": counts,
                "by deficits": by_type,
                "upper survivors": len(survivors),
            },
            indent=2,
        )
    )
    return int(bool(survivors))


if __name__ == "__main__":
    raise SystemExit(main())
