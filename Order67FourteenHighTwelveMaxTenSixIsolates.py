"""Necessary high projections for six (8,8) highs and independence twelve."""

from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67TerminalScreen import FLOOR, independent_masks, vertices


ISOLATES = 6
ORDER = 12
FULL = (1 << 8) - 1
EXPECTED = {'graphs': 410, 'marked-geometry': 222, 'global': 222, 'isolated': 207,
            'marks': 329, 'mark-option': 19, 'refined': 2}


def support_rows(adj, lows):
    for support in independent_masks(adj, FULL):
        chosen = tuple(vertices(support))
        crosses = tuple((row & support).bit_count() for row in adj)
        outside = tuple(vertices(FULL ^ support))
        grade = sum(adj[v].bit_count() + lows[v] - 5 for v in chosen)
        deficit = sum(8 - lows[v] for v in chosen)
        excess = sum(max(0, crosses[v] - 2) for v in outside)
        shortage = sum(max(0, 2 - crosses[v]) for v in outside)
        yield support, len(chosen), grade, deficit, excess, shortage, crosses


def maximum_option(rows):
    for _, count, grade, deficit, excess, shortage, _ in rows:
        for z in range(ISOLATES + 1):
            t = count + z
            if t > ORDER or 5 * ORDER + grade + 3 * z - excess < FLOOR[ORDER]:
                continue
            if deficit + shortage + 2 * (ISOLATES - z) <= 5 * ORDER + 28 + t - FLOOR[ORDER]:
                return True
    return False


def terminal_option(rows, mark, degree, low):
    grade_mark = degree + low
    other_isolates = ISOLATES - (mark is None)
    for n in range(max(9, grade_mark), ORDER + 1):
        moves = n - grade_mark
        for support, count, grade, deficit, excess, shortage, crosses in rows:
            if mark is None:
                kept = 0
            else:
                if support & (1 << mark):
                    continue
                kept = crosses[mark]
            lost = degree - kept
            if lost > moves:
                continue
            r = max(0, low - moves + lost)
            e = excess + max(0, r + kept - 2) - max(0, kept - 2)
            q = shortage if mark is None else shortage - max(0, 2 - kept)
            for z in range(min(other_isolates, 2 * moves) + 1):
                t = count + z
                if t + r > n or t > degree + 2 * moves - lost:
                    continue
                if 5 * n + grade + 3 * z - e < FLOOR[n]:
                    continue
                if deficit + q + 2 * (other_isolates - z) <= 5 * n + 28 + t - r - FLOOR[n]:
                    return True
    return False


def refined_options(adj, degrees, caps, mark):
    domains = tuple((caps[i],) if i == mark else
                    tuple(c for c in range(max(0, 6 - h), caps[i] + 1)
                          if (h, c) != (7, 3)) for i, h in enumerate(degrees))
    while True:
        rows = tuple(support_rows(adj, tuple(map(max, domains))))
        if not maximum_option(rows) or not terminal_option(rows, None, 0, 8):
            return False
        updated = tuple(tuple(c for c in domain
                              if h + c == 6 or terminal_option(rows, i, h, c))
                        for i, (h, domain) in enumerate(zip(degrees, domains)))
        if not all(updated):
            return False
        if updated == domains:
            return True
        domains = updated


def replay():
    counts = Counter()
    for adj in triangle_free_atlas(8):
        counts['graphs'] += 1
        degrees = tuple(row.bit_count() for row in adj)
        marks = tuple(v for v, h in enumerate(degrees) if 4 <= h <= 6)
        if not marks:
            continue
        counts['marked-geometry'] += 1
        caps = tuple(min(6 if h == 3 else 7, 10 - h) for h in degrees)
        rows = tuple(support_rows(adj, caps))
        if not maximum_option(rows):
            continue
        counts['global'] += 1
        if not terminal_option(rows, None, 0, 8):
            continue
        counts['isolated'] += 1
        for mark in marks:
            counts['marks'] += 1
            if not terminal_option(rows, mark, degrees[mark], caps[mark]):
                continue
            counts['mark-option'] += 1
            if not refined_options(adj, degrees, caps, mark):
                continue
            counts['refined'] += 1
            centers = sum(1 << i for i, h in enumerate(degrees) if h == 6)
            if centers.bit_count() != 2 or not centers & (1 << mark):
                raise ValueError(f'Unexpected surviving marked geometry: {adj}, mark {mark}')
            for v, row in enumerate(adj):
                expected_neighbors = FULL ^ centers if centers & (1 << v) else centers
                if row != expected_neighbors:
                    raise ValueError(f'Unexpected edges at vertex {v} of {adj}')
    if dict(counts) != EXPECTED:
        raise ValueError(f'Expected {EXPECTED}, found {dict(counts)}')
    return dict(counts)


if __name__ == '__main__':
    print(json.dumps(replay(), sort_keys=True))
