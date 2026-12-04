"""Rooted high-graph census with zero marks and at most five spokes at grade ten.

Compile the adjacent Rust source as a dynamic library with rustc -O --crate-type
cdylib. Pass the library path to this replay. Outside groups consist of
triangle-free graphs up to isomorphism and are checked against Burnside counts.

The optional degree-five P-root replay fixes the chosen root at (10,5).
Every surviving degree-five geometry has such a root after relabeling.
In this mode the maximum counter counts cases passing both initial rank gates.
"""

import argparse
import ctypes
import json
from collections import Counter
from pathlib import Path
from random import Random

from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenOneIsolateNoD import fixed_multisets
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import independent, triangle_free_atlas

WIDTH = 14
ROOT = WIDTH - 1
ADJACENCY = ctypes.c_uint16 * WIDTH
DOMAINS = ctypes.c_uint8 * WIDTH
COUNTS = ctypes.c_uint64 * 4
COUNTER_NAMES = ("rooted", "max root", "maximum", "refined")
PROGRESS = ctypes.CFUNCTYPE(None, ctypes.POINTER(COUNTS))
CANDIDATE = ctypes.CFUNCTYPE(
    ctypes.c_int, ctypes.POINTER(ADJACENCY), ctypes.POINTER(DOMAINS)
)
LOW_GOOD = ((9, 7), (9, 6), (10, 5))
ROOT_P_EXPECTED = {
    "rooted": 888964871,
    "max root": 517065146,
    "maximum": 12459972,
    "refined": 821,
    "local": 2129,
    "joint": 779,
}
EXPECTED = {
    6: {
        "rooted": 236963732,
        "max root": 216668698,
        "maximum": 23822123,
        "refined": 67,
        "local": 168,
        "joint": 140,
    },
    7: {
        "rooted": 34891042,
        "max root": 34177523,
        "maximum": 4157203,
        "refined": 53,
        "local": 154,
        "joint": 94,
    },
    8: {
        "rooted": 2912911,
        "max root": 2889172,
        "maximum": 470738,
        "refined": 7,
        "local": 7,
        "joint": 6,
    },
    9: {"rooted": 150040, "max root": 149297, "maximum": 40134},
    10: {"rooted": 5918, "max root": 5892, "maximum": 2916},
}


def emit(**fields):
    print(json.dumps(fields), flush=True)


def parse_domains(masks):
    return tuple(tuple(c for c in range(8) if mask & (1 << c)) for mask in masks)


def initial(graph):
    degrees = tuple(row.bit_count() for row in graph)
    caps = tuple(min(7, 9 - h) if h < 5 else 10 - h for h in degrees)
    return degrees, caps


def python_domains(graph, *, root_p=False):
    degrees, caps = initial(graph)
    if root_p and (degrees[ROOT] != 5 or max(degrees) != 5):
        raise ValueError("The P-root projection requires a distinguished maximum high degree five")
    shape = HighProjection(graph, 12, isolate_count=0, upper_lows=caps)
    try:
        top = shape.sums(caps)
        if root_p and not shape.possible(shape.patterns(ROOT, 5), top):
            return 0, ()
        if not shape.possible(shape.global_options, top):
            return 0, ()
        labels = tuple(
            (5,) if root_p and v == ROOT else tuple(range(max(0, 6 - h), c + 1))
            for v, (h, c) in enumerate(zip(degrees, caps, strict=True))
        )
        domains = tight_domains(shape, labels, (), ())
        if not domains or not any(
            h + max(domain) == 10 for h, domain in zip(degrees, domains, strict=True)
        ):
            return 1, ()
        return 2, domains
    finally:
        HighProjection.patterns.cache_clear()


def exact_labels(graph, domains, *, root_p=False):
    if root_p and domains[ROOT] != (5,):
        raise ValueError("The P-root domain must contain exactly five spokes")
    degrees, caps = initial(graph)
    shape = HighProjection(graph, 12, isolate_count=0, upper_lows=caps)
    try:
        for label in supported_labels(shape, degrees, domains, ()):
            if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
                continue
            record = graph, (0,) * WIDTH, 0, 0, label
            joint, _, stats = overlap_search(
                record, independence=12, low_good_types=LOW_GOOD
            )
            yield dict(graph=graph, label=label, joint=joint, stats=stats)
    finally:
        HighProjection.patterns.cache_clear()


def load_native(path, *, root_p=False):
    library = ctypes.CDLL(str(path.resolve()))
    project = library.project_root_p if root_p else library.project
    project.argtypes = (ctypes.POINTER(ctypes.c_uint16), ctypes.POINTER(ctypes.c_uint8))
    project.restype = ctypes.c_int
    scan_group = library.scan_group_root_p if root_p else library.scan_group
    scan_group.argtypes = (
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.POINTER(COUNTS),
        PROGRESS,
        CANDIDATE,
    )
    scan_group.restype = ctypes.c_int
    return project, scan_group


def native_domains(project, graph):
    result = DOMAINS()
    stage = project(ADJACENCY(*graph), result)
    if stage not in (0, 1, 2):
        raise ValueError(("invalid projection stage", graph, stage))
    return stage, parse_domains(result) if stage == 2 else ()


def geometry(outside, spokes):
    peak = len(spokes)
    old = tuple((row << peak) | (1 << ROOT) for row in spokes)
    tail = tuple(
        (row << peak)
        | sum(1 << i for i, spoke in enumerate(spokes) if spoke & (1 << j))
        for j, row in enumerate(outside)
    )
    return (*old, *tail, (1 << peak) - 1)


def audit(project, peaks, *, root_p=False, first=0, stop=None):
    rng = Random(151)
    counts = Counter()
    for peak in peaks:
        for outside in triangle_free_atlas(ROOT - peak)[first:stop]:
            neighborhood = tuple(
                mask for mask in range(1 << len(outside)) if independent(outside, mask)
            )
            for _ in range(5):
                spokes = tuple(sorted(rng.choices(neighborhood, k=peak)))
                graph = geometry(outside, spokes)
                if max(row.bit_count() for row in graph) > (5 if root_p else 10):
                    continue
                actual = native_domains(project, graph)
                expected = python_domains(graph, root_p=root_p)
                if actual != expected:
                    raise ValueError(("domain mismatch", graph, actual, expected))
                counts[actual[0]] += 1
    emit(audit=counts, **({"root_p": True} if root_p else {}))


def count_map(values):
    return Counter(
        {key: count for key, count in zip(COUNTER_NAMES, values, strict=True) if count}
    )


def outside_automorphism_tables(graph):
    """Extend bijections that preserve degrees and already assigned edges."""
    size = len(graph)
    degrees = tuple(row.bit_count() for row in graph)
    allowed = tuple(
        tuple(w for w, other in enumerate(degrees) if d == other) for d in degrees
    )
    order = sorted(range(size), key=lambda i: (len(allowed[i]), -degrees[i], i))
    image = [0] * size

    def visit(depth, used):
        if depth == size:
            mapped = [0] * (1 << size)
            for mask in range(1, len(mapped)):
                low = mask & -mask
                mapped[mask] = mapped[mask ^ low] | (1 << image[low.bit_length() - 1])
            yield tuple(mapped)
            return
        v = order[depth]
        for w in allowed[v]:
            if used & (1 << w):
                continue
            if any(
                bool(graph[v] & (1 << u)) != bool(graph[w] & (1 << image[u]))
                for u in order[:depth]
            ):
                continue
            image[v] = w
            yield from visit(depth + 1, used | (1 << w))

    yield from visit(0, 0)


def outside_orbits(graph, width):
    masks = tuple(mask for mask in range(1 << len(graph)) if independent(graph, mask))
    fixed, group_order = 0, 0
    for table in outside_automorphism_tables(graph):
        fixed += fixed_multisets(masks, table, width)
        group_order += 1
    orbits, remainder = divmod(fixed, group_order)
    if remainder:
        raise ValueError(("nonintegral orbit count", graph, width))
    return orbits


def scan(peak, scan_group, first=0, stop=None, *, root_p=False):
    totals = Counter()
    groups = triangle_free_atlas(ROOT - peak)
    indices = range(len(groups))[first:stop]
    expected = {i: outside_orbits(groups[i], peak) for i in indices}
    scope = {"root_p": True} if root_p else {}
    emit(degree=peak, total_groups=len(groups), root_counts=expected, **scope)
    for i in indices:
        outside = groups[i]
        errors = []
        exact_counts = Counter()

        @PROGRESS
        def progress(values):
            emit(degree=peak, group=i, checkpoint=count_map(values.contents))

        @CANDIDATE
        def candidate(columns, domain_mask):
            graph = tuple(columns.contents)
            domains = parse_domains(domain_mask.contents)
            try:
                if python_domains(graph, root_p=root_p) != (2, domains):
                    raise ValueError(("native candidate mismatch", graph, domains))
                for row in exact_labels(graph, domains, root_p=root_p):
                    exact_counts["local"] += 1
                    exact_counts["joint"] += row["joint"]
                    emit(**row)
            except Exception as exc:
                errors.append(exc)
                return -1
            return 0

        identity = tuple(range(1 << len(outside)))
        maps = tuple(
            table for table in outside_automorphism_tables(outside) if table != identity
        )
        neighbors = tuple(
            mask for mask in range(1 << len(outside)) if independent(outside, mask)
        )
        counts = COUNTS()
        status = scan_group(
            (ctypes.c_uint8 * len(outside))(*outside),
            (ctypes.c_uint8 * len(neighbors))(*neighbors),
            (ctypes.c_uint8 * (len(maps) << len(outside)))(
                *(v for table in maps for v in table)
            ),
            peak,
            len(neighbors),
            len(maps),
            counts,
            progress,
            candidate,
        )
        if errors:
            raise errors[0]
        if status != 0 or counts[0] != expected[i]:
            raise ValueError(
                ("orbit count disagreement", peak, i, status, counts[0], expected[i])
            )
        result = count_map(counts) + exact_counts
        emit(degree=peak, group=i, finished=result)
        totals.update(result)
    expected_totals = ROOT_P_EXPECTED if root_p else EXPECTED.get(peak)
    if len(indices) == len(groups) and expected_totals is not None and totals != Counter(expected_totals):
        raise ValueError(("unexpected complete census", peak, totals))
    emit(degree=peak, finished=totals, groups=tuple(indices), **scope)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument(
        "--degree", type=int, choices=range(5, 11), nargs="+", required=True
    )
    parser.add_argument("--group-start", type=int, default=0)
    parser.add_argument("--group-stop", type=int)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--root-p", action="store_true", help="fix the degree-five root at (10,5)")
    args = parser.parse_args()
    if args.group_start < 0 or (
        args.group_stop is not None and args.group_stop <= args.group_start
    ):
        parser.error("Choose a nonempty range of outside groups")
    if args.root_p and args.degree != [5]:
        parser.error("--root-p requires --degree 5")
    project, scan_group = load_native(args.native, root_p=args.root_p)
    if args.audit:
        audit(project, args.degree, root_p=args.root_p, first=args.group_start, stop=args.group_stop)
    else:
        for peak in args.degree:
            scan(peak, scan_group, args.group_start, args.group_stop, root_p=args.root_p)


if __name__ == "__main__":
    main()
