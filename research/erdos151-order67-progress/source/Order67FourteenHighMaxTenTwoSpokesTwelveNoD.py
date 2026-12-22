"""Rooted grade-ten census with two bare isolates, no (10,7) and no (10,6)."""

import argparse
from collections import Counter
import ctypes
from functools import partial
from hashlib import sha256
from itertools import islice
import json
from pathlib import Path
from random import Random
from time import perf_counter

from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenFourIsolates import automorphism_tables
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedD import receipt_records
from Order67FourteenHighSixXSevenUsedGradeTen import independent, triangle_free_atlas


ROOT = 11
MARKS = (12, 13)
NO_FORBIDDEN_TYPE = (-1, -1)
STAGES = ('rooted', 'maximum', 'isolate', 'root rank', 'refined', 'local', 'joint')
EXPECTED_COUNTS = {
    5: (1205022, 990590, 701588, 142882, 151, 851, 285),
    6: (244263, 197063, 118351, 96744, 4, 247, 0),
    7: (28913, 23692, 10644, 10356, 0, 0, 0),
    8: (2290, 2002, 446, 443, 0, 0, 0),
    9: (155, 148, 7, 7, 0, 0, 0),
    10: (11, 11, 0, 0, 0, 0, 0),
}
EXPECTED_LABEL_HASHES = {
    5: '78248a50be6ff0abd75dbebd14fb85f465149ad984eed4531a43e92d3477be8e',
    6: 'd205f2740c75b9bc34e57f94d28cf5bfb421d0af675ef8c5359f87352a1a723e',
}


def load_native(path):
    library = ctypes.CDLL(str(path.resolve()))
    native = library.project
    native.argtypes = (ctypes.POINTER(ctypes.c_uint16), ctypes.POINTER(ctypes.c_uint8),
                       ctypes.c_size_t, ctypes.POINTER(ctypes.c_uint8))
    native.restype = ctypes.c_int
    return native


def native_gate(native, graph, caps, root):
    output = (ctypes.c_uint8 * 12)()
    stage = native((ctypes.c_uint16 * 12)(*graph), (ctypes.c_uint8 * 12)(*caps), root, output)
    if not 0 <= stage <= 4:
        raise ValueError(f'Invalid native input: {root}, {graph}, {caps}')
    domains = tuple(tuple(c for c in range(8) if row & (1 << c)) for row in output) if stage == 4 else ()
    return stage, domains


def python_gate(graph, caps, root):
    shape = HighProjection(graph, 12, isolate_count=2, upper_lows=caps)
    try:
        sums = shape.sums(caps)
        if not shape.possible(shape.global_options, sums):
            return 0, ()
        if not shape.possible(shape.isolated_options, sums):
            return 1, ()
        if not shape.possible(shape.patterns(root, caps[root]), sums):
            return 2, ()
        domains = shape.refine(root, forbidden_type=NO_FORBIDDEN_TYPE)
        return (4, domains) if domains else (3, ())
    finally:
        HighProjection.patterns.cache_clear()


def degree_caps(graph):
    degrees = tuple(row.bit_count() for row in graph)
    caps = tuple(min(6 if h == 3 else 5 if h == 4 else 7, 10 - h)
                 for h in degrees)
    return degrees, caps


def patterns(neighborhoods, automorphisms, width):
    def visit(prefix, first):
        if len(prefix) == width:
            yield prefix
            return
        for index in range(first, len(neighborhoods)):
            extended = (*prefix, neighborhoods[index])
            if any(tuple(sorted(table[mask] for mask in extended)) < extended
                   for table in automorphisms):
                continue
            yield from visit(extended, index)
    yield from visit((), 0)


def graph_for(outside, rows):
    degree = len(rows)
    spokes = tuple((mask << degree) | (1 << ROOT) for mask in rows)
    tail = tuple((mask << degree) | sum(1 << i for i, row in enumerate(rows) if row & (1 << j))
                 for j, mask in enumerate(outside))
    return (*spokes, *tail, (1 << degree) - 1)


def rooted_graphs(degree):
    for index, outside in enumerate(triangle_free_atlas(ROOT - degree)):
        neighborhoods = tuple(mask for mask in range(1 << len(outside)) if independent(outside, mask))
        maps = tuple(automorphism_tables(outside))
        for rows in patterns(neighborhoods, maps, degree):
            yield index, rows, graph_for(outside, rows)


def audit_cases(receipts, rng):
    for degree in (5, 6, 7, 8, 9, 10):
        for outside in triangle_free_atlas(ROOT - degree):
            neighborhoods = tuple(mask for mask in range(1 << len(outside)) if independent(outside, mask))
            maps = tuple(automorphism_tables(outside))
            choices = set(islice(patterns(neighborhoods, maps, degree), 3))
            choices.update(tuple(sorted(rng.choices(neighborhoods, k=degree))) for _ in range(8))
            for rows in sorted(choices):
                graph = graph_for(outside, rows)
                _, caps = degree_caps(graph)
                yield graph, caps, ROOT
    for record in receipt_records(receipts):
        if 'graph' in record and rng.randrange(13) == 0:
            yield tuple(record['graph']), tuple(record['label']), 6


def audit(native, receipts):
    counts = Counter()
    elapsed = Counter()
    for graph, caps, root in audit_cases(receipts, Random(151)):
        start = perf_counter()
        actual = native_gate(native, graph, caps, root)
        elapsed['native'] += perf_counter() - start
        start = perf_counter()
        expected = python_gate(graph, caps, root)
        elapsed['python'] += perf_counter() - start
        if actual != expected:
            raise ValueError(f'Domain discrepancy: {graph}, {caps}, {actual}, {expected}')
        counts[actual[0]] += 1
    print(json.dumps(dict(audits=counts, runtime=elapsed)), flush=True)


def exact_labels(graph, degrees, caps, domains):
    mark_lows = (8, 8)
    shape = HighProjection((*graph, 0, 0), 12, isolate_count=0, upper_lows=(*caps, *mark_lows))
    initial = tuple((c,) if v == ROOT else tuple(range(max(0, 6 - d), c + 1))
                    for v, (d, c) in enumerate(zip(degrees, caps, strict=True)))
    try:
        if domains != tight_domains(shape, initial, mark_lows, MARKS):
            raise ValueError(f'Native candidate differs from its explicit domains: {graph}')
        for label in supported_labels(shape, degrees, domains, MARKS):
            record = (graph, (0,) * len(graph), 0, 2, label)
            joint, _, stats = overlap_search(record, independence=12, low_good_types=((9, 7),))
            yield dict(graph=graph, label=label, joint=joint, stats=stats)
    finally:
        HighProjection.patterns.cache_clear()


def scan(project, degree):
    counts = Counter()
    digest = sha256()
    for group, pattern, graph in rooted_graphs(degree):
        counts['rooted'] += 1
        degrees, caps = degree_caps(graph)
        stage, domains = project(graph, caps, ROOT)
        counts.update(STAGES[1:stage + 1])
        if domains:
            for record in exact_labels(graph, degrees, caps, domains):
                counts['local'] += 1
                counts['joint'] += record['joint']
                label = json.dumps((graph, record['label']), separators=(',', ':'))
                digest.update((label + '\n').encode())
                print(json.dumps(record), flush=True)
        if counts['rooted'] % 10000 == 0:
            print(json.dumps(dict(checkpoint=counts, group=group, pattern=pattern)), flush=True)
    if tuple(counts[name] for name in STAGES) != EXPECTED_COUNTS[degree]:
        raise ValueError(f'Unexpected degree-{degree} census: {counts}')
    if degree in EXPECTED_LABEL_HASHES and digest.hexdigest() != EXPECTED_LABEL_HASHES[degree]:
        raise ValueError(f'Unexpected degree-{degree} label fingerprint: {digest.hexdigest()}')
    print(json.dumps(dict(finished=degree, counts=counts, label_sha256=digest.hexdigest())), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit', type=Path, help='Compare projections using a D-XII census receipt')
    parser.add_argument('--degree', type=int, choices=tuple(EXPECTED_COUNTS))
    parser.add_argument('--native', type=Path, help='Optional compiled Rust projection library')
    args = parser.parse_args()
    if args.degree is None and args.audit is None:
        parser.error('choose --degree or --audit')
    project = python_gate
    if args.native:
        native = load_native(args.native)
        project = partial(native_gate, native)

    if args.audit:
        if not args.native:
            parser.error('--audit needs --native')
        audit(native, args.audit)
    if args.degree is not None:
        scan(project, args.degree)


if __name__ == '__main__':
    main()
