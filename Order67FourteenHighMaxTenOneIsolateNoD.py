"""Rooted h>=6 replay for one isolate, no T and no D.

Build the adjacent Rust source as a dynamic library with rustc -O --crate-type
cdylib, then pass its path with --native. Run --audit and --degree 6 7 8 9 10.
The two joint labels are inputs to a separate actual-low exclusion, not a
proof of that exclusion. All arithmetic and overlap tests are necessary cuts.
"""

import argparse
from collections import Counter
import ctypes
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
from Order67FourteenHighSixXSevenUsedGradeTen import independent, triangle_free_atlas

ROOT = 12
SPARE = (-1, -1)
EXPECTED = {
    6: dict(
        rooted=6665764,
        maximum=2792428,
        isolate=1756779,
        **{"root rank": 1479264, "degree prunes": 1},
        refined=12,
        local=142,
        joint=2,
    ),
    7: dict(
        rooted=863102,
        maximum=388781,
        isolate=187959,
        **{"root rank": 184963, "degree prunes": 1},
    ),
    8: dict(
        rooted=67272,
        maximum=35815,
        isolate=12133,
        **{"root rank": 12111, "degree prunes": 1},
    ),
    9: dict(
        rooted=3740, maximum=2581, isolate=437, **{"root rank": 437, "degree prunes": 1}
    ),
    10: dict(rooted=197, maximum=174, **{"degree prunes": 1}),
}
JOINT = frozenset(
    {
        (
            (4288, 4288, 4864, 4864, 7168, 7168, 3, 3, 12, 12, 48, 48, 63),
            (6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 4),
        ),
        (
            (4160, 4160, 4480, 4480, 4480, 4480, 3, 60, 1596, 2304, 2304, 1536, 63),
            (7, 7, 6, 6, 6, 6, 7, 5, 4, 7, 7, 7, 4),
        ),
    }
)


def load_native(path):
    library = ctypes.CDLL(str(Path(path).resolve()))
    fn = library.project
    fn.argtypes = (
        ctypes.POINTER(ctypes.c_uint16),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint8),
    )
    fn.restype = ctypes.c_int
    return fn


def native_gate(fn, graph, caps):
    output = (ctypes.c_uint8 * 13)()
    stage = fn(
        (ctypes.c_uint16 * 13)(*graph), (ctypes.c_uint8 * 13)(*caps), ROOT, output
    )
    if not 0 <= stage <= 4:
        raise ValueError((graph, caps, stage))
    domains = (
        tuple(tuple(c for c in range(8) if row & (1 << c)) for row in output)
        if stage == 4
        else ()
    )
    return stage, domains


def python_gate(graph, caps):
    shape = HighProjection(graph, 12, isolate_count=1, upper_lows=caps)
    try:
        sums = shape.sums(caps)
        if not shape.possible(shape.global_options, sums):
            return 0, ()
        if not shape.possible(shape.isolated_options, sums):
            return 1, ()
        if not shape.possible(shape.patterns(ROOT, caps[ROOT]), sums):
            return 2, ()
        domains = shape.refine(ROOT, forbidden_type=SPARE)
        return (4, domains) if domains else (3, ())
    finally:
        HighProjection.patterns.cache_clear()


def degree_caps(graph):
    degree = tuple(row.bit_count() for row in graph)
    return degree, tuple(
        min(6 if h == 3 else 5 if h == 4 else 7, 10 - h) for h in degree
    )


def patterns(neighborhoods, automorphisms, width):
    def visit(prefix, first):
        if len(prefix) == width:
            yield prefix
            return
        for i in range(first, len(neighborhoods)):
            extended = (*prefix, neighborhoods[i])
            if any(
                tuple(sorted(table[m] for m in extended)) < extended
                for table in automorphisms
            ):
                continue
            yield from visit(extended, i)

    yield from visit((), 0)


def graph_for(outside, rows):
    degree = len(rows)
    spokes = tuple((mask << degree) | (1 << ROOT) for mask in rows)
    tail = tuple(
        (mask << degree) | sum(1 << i for i, row in enumerate(rows) if row & (1 << j))
        for j, mask in enumerate(outside)
    )
    return (*spokes, *tail, (1 << degree) - 1)


def rooted_graphs(degree):
    for index, outside in enumerate(triangle_free_atlas(ROOT - degree)):
        neighbors = tuple(
            mask for mask in range(1 << len(outside)) if independent(outside, mask)
        )
        automorphisms = tuple(automorphism_tables(outside))
        for rows in patterns(neighbors, automorphisms, degree):
            yield index, rows, graph_for(outside, rows)


def fixed_multisets(neighbors, table, width):
    unseen = set(neighbors)
    choices = [1] + [0] * width
    while unseen:
        start = min(unseen)
        v, size = start, 0
        while True:
            unseen.remove(v)
            size += 1
            v = table[v]
            if v == start:
                break
        for n in range(size, width + 1):
            choices[n] += choices[n - size]
    return choices[width]


def orbit_count(outside, width):
    identity = tuple(range(1 << len(outside)))
    neighbors = tuple(m for m in identity if independent(outside, m))
    maps = (identity, *automorphism_tables(outside))
    total = sum(fixed_multisets(neighbors, table, width) for table in maps)
    result, remainder = divmod(total, len(maps))
    if remainder:
        raise ValueError("Nonintegral Burnside orbit count")
    return result


def explicit_domains(graph, caps):
    shape = HighProjection((*graph, 0), 12, isolate_count=0, upper_lows=(*caps, 8))
    initial = tuple(
        (c,) if i == ROOT else tuple(range(max(0, 6 - h), c + 1))
        for i, (h, c) in enumerate(zip(shape.degrees, caps, strict=False))
    )
    try:
        return tight_domains(shape, initial, (8,), (13,))
    finally:
        HighProjection.patterns.cache_clear()


def audit(fn):
    rng = Random(151)
    counts = Counter()
    elapsed = Counter()
    for degree in (7, 8, 9, 10):
        for outside in triangle_free_atlas(ROOT - degree):
            neighbors = tuple(
                m for m in range(1 << len(outside)) if independent(outside, m)
            )
            maps = tuple(automorphism_tables(outside))
            choices = set(islice(patterns(neighbors, maps, degree), 3))
            choices.update(
                tuple(sorted(rng.choices(neighbors, k=degree))) for _ in range(8)
            )
            for rows in sorted(choices):
                graph = graph_for(outside, rows)
                degrees, caps = degree_caps(graph)
                if max(degrees) > 10:
                    counts["degree prunes"] += 1
                    continue
                start = perf_counter()
                actual = native_gate(fn, graph, caps)
                elapsed["native"] += perf_counter() - start
                start = perf_counter()
                expected = python_gate(graph, caps)
                elapsed["python"] += perf_counter() - start
                if actual != expected:
                    raise ValueError(("native mismatch", graph, caps, actual, expected))
                if actual[0] == 4:
                    if actual[1] != explicit_domains(graph, caps):
                        raise ValueError(("explicit domain mismatch", graph, caps))
                    counts["explicit nonempty"] += 1
                counts[f"stage {actual[0]}"] += 1
    print(json.dumps({"audit": counts, "seconds": elapsed}), flush=True)


def exact_labels(graph, degree, caps, domains):
    if domains != explicit_domains(graph, caps):
        raise ValueError(("explicit domain mismatch", graph, caps))
    shape = HighProjection((*graph, 0), 12, isolate_count=0, upper_lows=(*caps, 8))
    try:
        for label in supported_labels(shape, degree, domains, (13,)):
            record = (graph, (0,) * 13, 0, 1, label)
            joint, _, stats = overlap_search(
                record, independence=12, low_good_types=((9, 7),)
            )
            yield {"graph": graph, "label": label, "joint": joint, "stats": stats}
    finally:
        HighProjection.patterns.cache_clear()


def scan(fn, degree):
    groups = tuple(triangle_free_atlas(ROOT - degree))
    expected = tuple(orbit_count(g, degree) for g in groups)
    counts = Counter()
    per_group = Counter()
    joint = set()
    stages = ("maximum", "isolate", "root rank", "refined")
    print(
        json.dumps(
            {
                "degree": degree,
                "burnside_total": sum(expected),
                "group_counts": expected,
            }
        ),
        flush=True,
    )
    for group, pattern, graph in rooted_graphs(degree):
        counts["rooted"] += 1
        per_group[group] += 1
        degrees, caps = degree_caps(graph)
        if max(degrees) > 10:
            counts["degree prunes"] += 1
            continue
        stage, domains = native_gate(fn, graph, caps)
        counts.update(stages[:stage])
        if domains:
            if (stage, domains) != python_gate(graph, caps):
                raise ValueError(("native candidate mismatch", graph))
            for record in exact_labels(graph, degrees, caps, domains):
                counts["local"] += 1
                counts["joint"] += record["joint"]
                if record["joint"]:
                    joint.add((tuple(record["graph"]), tuple(record["label"])))
                print(json.dumps(record), flush=True)
        if counts["rooted"] % 1000 == 0:
            print(
                json.dumps(
                    {
                        "degree": degree,
                        "checkpoint": counts,
                        "group": group,
                        "pattern": pattern,
                    }
                ),
                flush=True,
            )
    observed = tuple(per_group[i] for i in range(len(groups)))
    if observed != expected:
        raise ValueError(("orbit count mismatch", degree, observed, expected))
    if counts != Counter(EXPECTED[degree]):
        raise ValueError(("counter mismatch", degree, counts, EXPECTED[degree]))
    if joint != (JOINT if degree == 6 else frozenset()):
        raise ValueError(("joint labels mismatch", degree, joint))
    print(json.dumps({"finished": degree, "counts": counts}), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--native", required=True, help="Path to compiled adjacent Rust dynamic library"
    )
    p.add_argument("--audit", action="store_true")
    p.add_argument("--degree", type=int, choices=range(6, 11), nargs="+")
    args = p.parse_args()
    native = load_native(args.native)
    if args.audit:
        audit(native)
    for degree in args.degree or ():
        scan(native, degree)
