"""High-only replay after an exceptional twelve at each of four isolates."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "order67_ten_eight_replay")]

from projection import bits, has_high_family  # noqa: E402


W = tuple(range(10))
SELECTED = W[:5]
OMITTED = W[5:]
ISOLATES = tuple(range(10, 14))
ROOT_SUPPORT = bits((*SELECTED, 11, 12))
ROOT_ROW = (ROOT_SUPPORT, 12, 4, 0, 4)
INITIAL_GOOD = bits((*SELECTED, *ISOLATES))
ROOT_CUTS = {
    "cycle-ten": ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0)),
    "two-cycles": ((0, 1), (0, 1), (2, 3), (3, 4), (4, 2)),
}
EXPECTED = {
    "cycle-ten": (32, 32768, 16, 11, 0),
    "two-cycles": (64, 65536, 27, 12, 0),
}


def cut_completions(cut):
    base = [0] * 14
    for r, pair in enumerate(cut):
        for j in pair:
            w = OMITTED[j]
            base[r] |= 1 << w
            base[w] |= 1 << r
    eligible = tuple((v, w) for v, w in combinations(OMITTED, 2)
                     if not base[v] & base[w])
    for switches in product((False, True), repeat=len(eligible)):
        adj = base.copy()
        added = tuple(edge for edge, use in zip(eligible, switches, strict=True) if use)
        for v, w in added:
            adj[v] |= 1 << w
            adj[w] |= 1 << v
        if not any(adj[v] & adj[w] for v, w in added):
            yield tuple(adj)


def independent(adj, chosen):
    support = bits(chosen)
    return not any(adj[v] & support for v in chosen)


def r_row_shapes(adj, mark):
    """Store unlabeled crossings and choices for a (9,7) mark retaining both old highs."""
    for z in (3, 4):
        for chosen in combinations((w for w in W if w != mark), 8 - z):
            support = bits(chosen)
            if support & adj[mark] != adj[mark] or not independent(adj, chosen):
                continue
            cut = tuple((adj[w] & support).bit_count() for w in W
                        if w != mark and w not in chosen)
            excess = sum(max(0, d - 2) for d in cut)
            shortage = sum(max(0, 2 - d) for d in cut) + 2 * (4 - z)
            for js in combinations(ISOLATES, z):
                both = support | bits(js)
                if mark not in SELECTED or (both & ROOT_SUPPORT).bit_count() <= 3:
                    yield chosen, z, shortage, excess, both


def r_rows(shapes, low, grade):
    rows = []
    for chosen, z, shortage, excess, support in shapes:
        deficit = sum(8 - low[w] for w in chosen)
        raw = 20 + sum(grade[w] for w in chosen) + 8 * z - 88 - excess
        allowance = min(raw, 8 - deficit - shortage)
        if allowance >= 0:
            rows.append((support, 12, 4, allowance, 3))
    return tuple(rows)


def exceptional_w_supports(adj, r_marks):
    for chosen in combinations(r_marks, 5):
        if not independent(adj, chosen):
            continue
        support = bits(chosen)
        if all((adj[w] & support).bit_count() == 2 for w in W if w not in chosen):
            yield support


def replay(geometry):
    counts = Counter()
    for adj in cut_completions(ROOT_CUTS[geometry]):
        counts["graphs"] += 1
        high = tuple(v.bit_count() for v in adj)
        shapes = {w: tuple(r_row_shapes(adj, w)) for w in W if high[w] == 2}
        intervals = tuple(range(max(0, 6 - high[w]), min(7, 9 - high[w]) + 1)
                          for w in OMITTED)
        for labels in product(*intervals):
            counts["labels"] += 1
            low = (*(7,) * 5, *labels, *(8,) * 4)
            grade = tuple(c + h for c, h in zip(low, high, strict=True))
            domains = {w: r_rows(shapes[w], low, grade) for w in SELECTED}
            if not all(domains.values()):
                continue
            counts["initial R local"] += 1
            if not has_high_family(domains, INITIAL_GOOD):
                continue
            counts["initial R joint"] += 1
            marks = tuple(w for w in W if low[w] == 7 and high[w] == 2)
            domains.update({w: r_rows(shapes[w], low, grade) for w in marks if w not in SELECTED})
            possible = tuple(exceptional_w_supports(adj, marks))
            domains[10] = (ROOT_ROW,)
            for j in ISOLATES[1:]:
                domains[j] = tuple((s | bits(js), 12, 4, 0, 4) for s in possible
                                   for js in combinations((v for v in ISOLATES if v != j), 2))
            if has_high_family(domains, bits((*marks, *ISOLATES))):
                counts["joint all"] += 1
    fields = ("graphs", "labels", "initial R local", "initial R joint", "joint all")
    actual = tuple(counts[key] for key in fields)
    if actual != EXPECTED[geometry]:
        raise ValueError(f"Unexpected {geometry} counts {dict(zip(fields, actual))}")
    return dict(zip(fields, actual))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geometry", choices=ROOT_CUTS)
    args = parser.parse_args()
    print(json.dumps(replay(args.geometry), sort_keys=True), flush=True)
