"""Census (10,6) terminals with two bare high isolates and no (10,7)."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json

from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import vertices

MARKS = (12, 13)
MARK_LOWS = (8, 8)
D, R = (10, 6), (9, 7)
EXPECTED = {
    'XI1': (
        {'sorted cuts': 72, 'rooted cuts': 10, 'completed': 960, 'rooted': 268, 'D gates': 52},
    ),
    'XI2': (
        {'sorted cuts': 58, 'rooted cuts': 8, 'completed': 24367, 'rooted': 1887,
         'D gates': 143, 'optimistic': 1, 'refined': 1, 'local': 1},
        {'sorted cuts': 28, 'rooted cuts': 7, 'completed': 6080, 'rooted': 691, 'D gates': 60},
        {'sorted cuts': 6, 'rooted cuts': 2, 'completed': 80, 'rooted': 19, 'D gates': 5},
        {'sorted cuts': 10, 'rooted cuts': 6, 'completed': 4848, 'rooted': 178, 'D gates': 52},
    ),
}
XII_COUNTS = (
    (58, 0, 0), (556, 156, 154), (257, 0, 0), (936, 125, 43), (48, 26, 5),
    (1069, 71, 26), (935, 0, 0), (140, 52, 44), (762, 407, 289), (1343, 320, 194),
    (1924, 123, 106), (785, 205, 105), (78, 14, 13), (1587, 110, 91), (1244, 49, 40),
)
XII_LABEL_SHA256 = '47b406704304c471ccaaf69f934d1305ed6e832fd6a6f0815e185a1df266922b'


def receipt_records(path):
    data = path.read_bytes()
    encoding = 'utf-16' if data.startswith((b'\xff\xfe', b'\xfe\xff')) else 'utf-8-sig'
    for line in data.decode(encoding).splitlines():
        if line.startswith('{'):
            yield json.loads(line)


def profiles(rank):
    if rank == 'XI1':
        yield (D, D, D, R, R)
    elif rank == 'XI2':
        for hs in combinations_with_replacement((4, 5, 6), 4):
            if sum(hs) <= 18:
                yield tuple((10, 10 - h) for h in hs)
    else:
        types = tuple((b, c) for b in range(7, 11) for c in range(5, 8) if (b, c) != (10, 7))
        for selected in combinations_with_replacement(types, 6):
            if sum(7 - c for _, c in selected) <= 2 and sum(b for b, _ in selected) >= 54:
                yield selected


def columns(rank, selected):
    degree_sum = sum(b - c for b, c in selected)
    if rank == 'XI1':
        yield (2,) * 6
    elif rank == 'XI2':
        for sizes in combinations_with_replacement(range(3), 7):
            if sum(sizes) == degree_sum - 4:
                yield sizes
    else:
        grade = sum(b for b, _ in selected)
        deficit = sum(7 - c for _, c in selected)
        high_excess = grade - 54
        for sizes in combinations_with_replacement(range(min(2 + high_excess, len(selected)) + 1), 5):
            if (sum(sizes) == degree_sum - 4
                    and sum(max(0, 2 - n) for n in sizes) + deficit <= 2
                    and sum(max(0, n - 2) for n in sizes) <= high_excess):
                yield sizes


@cache
def masks_of_width(width, count):
    return tuple(sorted(sum(1 << v for v in chosen) for chosen in combinations(range(width), count)))


def column_masks(degrees, margins):
    width = len(degrees)
    stages = (4, *margins)
    chosen = []

    def visit(position, remaining, lower):
        if position == len(stages):
            yield tuple(chosen)
            return
        count = stages[position]
        available = sum(1 << v for v, n in enumerate(remaining) if n)
        forced = sum(1 << v for v, n in enumerate(remaining) if n == len(stages) - position)
        for mask in masks_of_width(width, count):
            if mask < lower or mask & ~available or forced & ~mask:
                continue
            values = tuple(n - bool(mask & (1 << v)) for v, n in enumerate(remaining))
            chosen.append(mask)
            floor = mask if position > 0 and position + 1 < len(stages) and count == stages[position + 1] else 0
            yield from visit(position + 1, values, floor)
            chosen.pop()

    if sum(degrees) != sum(stages) or max(degrees) > len(stages):
        return
    yield from visit(0, degrees, 0)


def perm_tables(selected):
    groups = defaultdict(list)
    width = len(selected)
    for i, kind in enumerate(selected):
        groups[kind].append(i)
    tables = []
    for images in product(*(permutations(group) for group in groups.values())):
        perm = list(range(width))
        for source, target in zip(groups.values(), images, strict=True):
            for i, j in zip(source, target, strict=True):
                perm[i] = j
        tables.append(tuple(sum(1 << perm[i] for i in vertices(mask)) for mask in range(1 << width)))
    return tuple(tables)


def completions(cut, root, counts):
    graph = list(cut)
    edges = tuple((u, v) for u, v in combinations(range(root + 1, 12), 2) if not cut[u] & cut[v])

    def visit(start):
        if any(row.bit_count() > 10 for row in graph[root + 1:]):
            counts['partial degree prunes'] += 1
            return
        yield tuple(graph)
        for index in range(start, len(edges)):
            u, v = edges[index]
            if graph[u] & graph[v]:
                continue
            graph[u] |= 1 << v
            graph[v] |= 1 << u
            yield from visit(index + 1)
            graph[u] ^= 1 << v
            graph[v] ^= 1 << u

    yield from visit(0)


def optimistic_d_gate(graph, degrees, caps, source):
    old = tuple(vertices(graph[source]))
    if sum(min(7 - caps[v], 3) for v in old) <= 2:
        return True
    if sum(degrees[v] for v in old) <= 18 and all(degrees[v] + caps[v] == 10 for v in old):
        return True
    old_types = tuple(degrees[v] for v in old)
    return (set(old_types) <= {2, 4} and old_types.count(4) <= 3 and old_types.count(2) <= 2
            and all(caps[v] >= (6 if degrees[v] == 4 else 7) for v in old))


class Projection(HighProjection):
    def __init__(self, graph, caps, root, rank):
        self.root = root
        self.root_support = (1 << root) - 1 | (1 << 12)
        if rank != 'XI1':
            self.root_support |= 1 << 13
        self.root_order = 12 if rank == 'XII' else 11
        super().__init__((*graph, 0, 0), 12, isolate_count=0, upper_lows=(*caps, *MARK_LOWS))

    def keeps(self, source, order, support):
        return source != self.root or (order == self.root_order and support == self.root_support)

    @cache
    def patterns(self, source, c):
        return tuple(row for row in super().patterns(source, c) if self.keeps(source, row.n, row.support))


def refine(graph, caps, root, rank, counts, emit):
    degrees = tuple(row.bit_count() for row in graph)
    pinned_d = tuple(i for i in range(root + 1) if degrees[i] == 4 and caps[i] == 6)
    if any(not optimistic_d_gate(graph, degrees, caps, v) for v in pinned_d):
        return
    counts['D gates'] += 1
    shape = Projection(graph, caps, root, rank)
    try:
        sums = shape.sums((*caps, *MARK_LOWS))
        if not shape.possible(shape.global_options, sums):
            return
        if not shape.possible(shape.patterns(12, 8), sums):
            return
        if any(not shape.possible(shape.patterns(i, caps[i]), sums) for i in range(root + 1)):
            return
        counts['optimistic'] += 1
        ranges = tuple((c,) if i <= root else tuple(range(max(0, 6 - h), c + 1))
                       for i, (h, c) in enumerate(zip(degrees, caps, strict=True)))
        domains = tight_domains(shape, ranges, MARK_LOWS, MARKS)
        if not domains:
            return
        counts['refined'] += 1
        for label in supported_labels(shape, degrees, domains, MARKS):
            counts['local'] += 1
            record = graph, (0,) * len(graph), 0, 2, label

            def row_filter(i, row):
                return shape.keeps(i, row.order, row.support)

            args = dict(independence=12, row_filter=row_filter, low_good_types=(D, R))
            joint, _, stats = overlap_search(record, **args)
            if rank == 'XII':
                counts['joint'] += joint
                if joint:
                    covered, pairs, stats = overlap_search(record, coverage=True, **args)
                    counts['covered'] += covered
                    if covered:
                        emit(dict(graph=graph, label=label, pairs=pairs, stats=stats))
            else:
                if joint:
                    raise ValueError(f'Compatible rows remain for {rank}: {graph}, {label}')
                emit(dict(rank=rank, graph=graph, label=label, stats=stats))
    finally:
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()


def replay(rank):
    digest = sha256()
    profile_count = 0

    def emit(record):
        if rank == 'XII':
            label = json.dumps((record['graph'], record['label']), separators=(',', ':'))
            digest.update((label + '\n').encode())
        print(json.dumps(record), flush=True)

    for index, selected in enumerate(profiles(rank)):
        profile_count += 1
        width = len(selected)
        degrees = tuple(b - c for b, c in selected)
        fixed = (*tuple(c for _, c in selected), 6)
        tables = perm_tables(selected)
        labels = (*tuple((1, *kind) for kind in selected), (2, 10, 6), *((0, 0, 0),) * (11 - width))
        cuts, seen = set(), set()
        counts = Counter()
        for q in columns(rank, selected):
            for masks in column_masks(degrees, q):
                counts['sorted cuts'] += 1
                key = min((table[masks[0]], tuple(sorted(table[m] for m in masks[1:]))) for table in tables)
                if key in cuts:
                    continue
                cuts.add(key)
                counts['rooted cuts'] += 1
                rows = tuple(sum(1 << (width + i) for i, mask in enumerate(masks) if mask & (1 << v))
                             for v in range(width))
                cut = (*rows, *masks)
                for graph in completions(cut, width, counts):
                    counts['completed'] += 1
                    caps = fixed + tuple(min(6 if row.bit_count() == 3 else 7, 10 - row.bit_count())
                                         for row in graph[width + 1:])
                    if not optimistic_d_gate(graph, tuple(row.bit_count() for row in graph), caps, width):
                        raise ValueError(f'Root gate rejected its own cut: {rank}, {selected}, {graph}')
                    key = canonical(graph, labels=labels)
                    if key in seen:
                        continue
                    seen.add(key)
                    counts['rooted'] += 1
                    refine(graph, caps, width, rank, counts, emit)
        result = dict(rank=rank, profile=index, selected=selected, counts=counts)
        if rank == 'XII':
            if (counts['rooted'], counts['local'], counts['covered']) != XII_COUNTS[index]:
                raise ValueError(f'Unexpected XII census in profile {index}: {counts}')
        elif counts != EXPECTED[rank][index]:
            raise ValueError(f'Unexpected census for {rank} profile {index}: {counts}')
        print(json.dumps(result), flush=True)
    if rank == 'XII':
        if profile_count != len(XII_COUNTS) or digest.hexdigest() != XII_LABEL_SHA256:
            raise ValueError(f'Unexpected XII label fingerprint: {profile_count}, {digest.hexdigest()}')
        print(json.dumps({'label sha256': digest.hexdigest()}), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rank', choices=(*EXPECTED, 'XII'), help='Replay one rank only')
    args = parser.parse_args()
    for rank in (args.rank,) if args.rank else EXPECTED:
        replay(rank)
