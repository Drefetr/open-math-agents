"""Generate selected-row witnesses for the sparse rooted (4,4) cuts."""

import argparse
from functools import cache
from itertools import combinations, groupby, permutations
import json

from Order67ResidualRootCertificates import (
    ATLAS,
    ROOT,
    allowed_indices,
    edge_count,
    has_edge,
    width_vectors,
    write_or_check,
)


SIDE_SIZE = 8
DENSITY_INTERVALS = {14: (39, 40), 15: (48, 48)}
BUCKETED_PAIRS = {(15, 211, 20), (15, 211, 33)}
BUCKETED_FORTY_NINE_SHARDS = {(211, 18, 4), (215, 19, 0)}
BUCKET_SIZE = 6


def cut_case(outside, neighbors, widths):
    """Find a small contradictory set of rows and independent triples."""
    indices = range(len(neighbors))
    side = range(len(outside))
    edges = tuple(
        (1 << a) | (1 << b)
        for a, b in combinations(side, 2)
        if not has_edge(outside, a, b)
    )
    misses = tuple(
        (1 << a) | (1 << b) for a, b in combinations(side, 2) if has_edge(outside, a, b)
    )
    triangles = tuple(
        sum(1 << a for a in triple)
        for triple in combinations(side, 3)
        if all(not has_edge(outside, a, b) for a, b in combinations(triple, 2))
    )
    triples = [
        triple
        for triple in combinations(indices, 3)
        if all(not has_edge(neighbors, a, b) for a, b in combinations(triple, 2))
    ]
    options = tuple(
        tuple(
            mask
            for mask in range(1 << len(outside))
            if mask.bit_count() == width
            and all(mask & triangle != triangle for triangle in triangles)
        )
        for width in widths
    )
    full = (1 << len(outside)) - 1

    @cache
    def compatible(adjacent, left, right):
        if adjacent:
            return all(left & right & edge != edge for edge in edges)
        return all((left | right) & miss for miss in misses)

    def allows_completion(rows, required):
        chosen = {}

        def search(remaining, domains):
            if not remaining:
                return True
            i = min(remaining, key=lambda row: (len(domains[row]), row))
            tail = [row for row in remaining if row != i]
            for mask in domains[i]:
                chosen[i] = mask
                needed = dict.fromkeys(tail, 0)
                valid = True
                for triple in required:
                    future = [j for j in triple if j not in chosen]
                    present = (
                        chosen.get(triple[0], 0)
                        | chosen.get(triple[1], 0)
                        | chosen.get(triple[2], 0)
                    )
                    if not future and present != full:
                        valid = False
                        break
                    if len(future) == 1:
                        needed[future[0]] |= full ^ present
                if valid and search(
                    tail,
                    {
                        j: tuple(
                            other
                            for other in domains[j]
                            if other & needed[j] == needed[j]
                            and compatible(has_edge(neighbors, i, j), mask, other)
                        )
                        for j in tail
                    },
                ):
                    return True
            chosen.pop(i, None)
            return False

        return search(rows, options)

    rows = sorted(indices, key=lambda i: (len(options[i]), i))
    if not allows_completion(rows, ()):
        triples = []
    else:
        if allows_completion(rows, triples):
            raise ValueError(f"Cut survives with width vector {widths}")
        for triple in tuple(triples):
            reduced = [entry for entry in triples if entry != triple]
            if not allows_completion(rows, reduced):
                triples = reduced
    for i in tuple(reversed(rows)):
        if any(i in triple for triple in triples):
            continue
        reduced = [entry for entry in rows if entry != i]
        if not allows_completion(reduced, triples):
            rows = reduced
    return tuple(rows), tuple(triples)


def density_interval(order, edge_limit):
    low, limit = DENSITY_INTERVALS[order]
    if edge_limit is None or edge_limit == limit:
        return low, limit
    if order == 15 and edge_limit == 49:
        return 49, 49
    raise ValueError(
        f"No density interval for order {order} and edge limit {edge_limit}"
    )


def crossing_widths(outside, neighbors, low, limit):
    degree = len(neighbors)
    base = (
        degree
        + SIDE_SIZE * (SIDE_SIZE - 1) // 2
        - edge_count(outside)
        + edge_count(neighbors)
    )
    for widths in width_vectors(SIDE_SIZE, neighbors, max(0, limit - base)):
        if sum(widths) >= max(0, low - base) and all(
            width <= 7 - row.bit_count() for width, row in zip(widths, neighbors)
        ):
            yield widths


def build_cases(levels, order, edge_limit=None):
    degree = order - SIDE_SIZE - 1
    low, limit = density_interval(order, edge_limit)
    for i_s in allowed_indices(levels[SIDE_SIZE]):
        outside = levels[SIDE_SIZE][i_s]
        for i_n in allowed_indices(levels[degree]):
            neighbors = levels[degree][i_n]
            certificates = {}
            count = 0
            for widths in crossing_widths(outside, neighbors, low, limit):
                count += 1
                rows, triples = cut_case(outside, neighbors, widths)
                canonical = tuple(
                    width if i in rows else 0 for i, width in enumerate(widths)
                )
                certificates.setdefault((canonical, rows, triples), None)
            yield i_s, i_n, count, tuple(certificates)


@cache
def neighbor_automorphisms(neighbors):
    degree = len(neighbors)
    degrees = [row.bit_count() for row in neighbors]
    pairs = [
        (i, j, has_edge(neighbors, i, j)) for i, j in combinations(range(degree), 2)
    ]
    return tuple(
        perm
        for perm in permutations(range(degree))
        if all(degrees[i] == degrees[perm[i]] for i in range(degree))
        and all(
            has_edge(neighbors, perm[i], perm[j]) == adjacent
            for i, j, adjacent in pairs
        )
    )


def select_forty_nine_witnesses(levels, previous_cases, cases):
    """Reuse prior exclusions and cover the other width profiles up to relabeling."""
    previous = {(s, n): witnesses for s, n, _, witnesses in previous_cases}
    raw_count = 0
    orbit_count = 0
    reused_count = 0
    selections = []
    routes = {}

    def matches(widths, witness):
        checked, rows, _ = witness
        return all(widths[i] == checked[i] for i in rows)

    for s, n, count, witnesses in cases:
        outside, neighbors = levels[8][s], levels[6][n]
        perms = neighbor_automorphisms(tuple(neighbors))
        orbits = {}
        profiles = list(crossing_widths(outside, neighbors, 49, 49))
        for widths in profiles:
            images = {tuple(widths[i] for i in perm) for perm in perms}
            orbits.setdefault(min(images), images)
        missing = {
            rep
            for rep, images in orbits.items()
            if not any(
                matches(w, witness) for w in images for witness in previous[s, n]
            )
        }
        raw_count += count
        orbit_count += len(orbits)
        reused_count += len(orbits) - len(missing)
        covers = [
            {rep for rep in missing if any(matches(w, witness) for w in orbits[rep])}
            for witness in witnesses
        ]
        chosen = []
        while missing:
            i = max(
                range(len(witnesses)), key=lambda index: len(covers[index] & missing)
            )
            used = covers[i] & missing
            if not used:
                raise ValueError(f"No witness covers the remaining orbits for {s}, {n}")
            chosen.append(witnesses[i])
            missing -= used
        selections.append((s, n, count, chosen))
        combined = (*previous[s, n], *chosen)
        routes[s, n] = [
            next(
                (p, j)
                for j, witness in enumerate(combined)
                for p, perm in enumerate(perms)
                if all(widths[perm[i]] == witness[0][i] for i in witness[1])
            )
            for widths in profiles
        ]
    return selections, (raw_count, orbit_count, reused_count), routes


def lean_witness(witness):
    widths, rows, triples = witness
    selected_triples = ", ".join(f"({i}, {j}, {k})" for i, j, k in triples)
    return f"({list(widths)}, {list(rows)}, [{selected_triples}])"


def numeric_parts(cases, weight_limit):
    part = []
    weight = 0
    for case in cases:
        witnesses = case[3]
        cost = len(witnesses) + 2 * sum(bool(triples) for _, _, triples in witnesses)
        if part and weight + cost > weight_limit:
            yield part
            part = []
            weight = 0
        part.append(case)
        weight += cost
    if part:
        yield part


def width_options(outside):
    triangle_masks = [
        sum(1 << i for i in tri)
        for tri in combinations(range(SIDE_SIZE), 3)
        if all(not has_edge(outside, i, j) for i, j in combinations(tri, 2))
    ]
    options = [[] for _ in range(SIDE_SIZE + 1)]
    for mask in range(1 << SIDE_SIZE):
        if all(mask & tri != tri for tri in triangle_masks):
            options[mask.bit_count()].append(mask)
    return options


def emit_width_options(levels):
    lines = [
        "import Order67ResidualRootCut",
        "import Order67TriangleFreeAtlasEightLevel8",
        "",
        "/-! Precomputed width domains for the three nonneighbor atlas graphs. -/",
        "namespace Erdos151.Order67",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "",
    ]
    for i_s in allowed_indices(levels[SIDE_SIZE]):
        options = width_options(levels[SIDE_SIZE][i_s])
        lines.extend(
            [
                f"abbrev residualRootWidthOptions{i_s} : Array (List Nat) :=",
                f"  #{options}",
                "",
                f"theorem residual_root_width_options_{i_s} :",
                f"    ResidualRootWidthOptionsValid 8 (atlasLevel8Rows[{i_s}]?.getD #[]) residualRootWidthOptions{i_s} := by",
                "  unfold ResidualRootWidthOptionsValid",
                "  decide +kernel",
                "",
            ]
        )
    lines += ["end Erdos151.Order67", ""]
    return ROOT / "Order67ResidualRootPackedWidthOptions.lean", "\n".join(
        lines
    ).encode()


def numeric_header(degree, description):
    return [
        "import Order67ResidualRootTripleWidths",
        "import Order67ResidualRootPairTables",
        "import Order67ResidualRootPackedWidthOptions",
        f"import Order67TriangleFreeAtlasEightLevel{degree}",
        "",
        f"/-! {description} -/",
        "namespace Erdos151.Order67",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "",
    ]


def emit_bucket_witness(i_s, i_n, index, witness, options, limit=48):
    case = "FifteenFortyNine" if limit == 49 else "Fifteen"
    case_word = case[0].lower() + case[1:]
    name = f"{case_word}TripleWitness{i_s}_{i_n}_{index}"
    module = f"Order67Residual{case}TripleS{i_s}N{i_n}Witness{index}"
    widths, rows, _ = witness
    domain = options[widths[rows[0]]]
    buckets = [domain[i : i + BUCKET_SIZE] for i in range(0, len(domain), BUCKET_SIZE)]
    if not buckets:
        buckets = [[]]
    neighbors = f"(atlasLevel6Rows[{i_n}]?.getD #[])"
    data = (
        f"8 6 {neighbors} residualRootCommon{i_s} residualRootTouching{i_s} "
        f"residualRootWidthOptions{i_s}"
    )
    lines = numeric_header(6, "First-row mask buckets for one rooted cut witness.")
    lines += [
        f"abbrev {name} : ResidualRootTripleWidthWitness := {lean_witness(witness)}",
        "",
    ]
    for i, bucket in enumerate(buckets):
        lines += [
            f"private theorem checkedBucket{i} :",
            f"    residualRootTripleWidthBucketCheck {data} {name} {bucket} = true := by",
            "  decide +kernel",
            "",
        ]
    checks = ", ".join(f"checkedBucket{i}" for i in range(len(buckets)))
    lines += [
        f"private abbrev buckets : List (List Nat) := {buckets}",
        "",
        f"theorem {name}_checked :",
        f"    residualRootTripleWidthWitnessCheckWithOptions {data} [{name}] = true := by",
        "  apply residual_root_triple_width_witness_checked_by_buckets (buckets := buckets)",
        "  · decide",
        "  · decide +kernel",
        "  · apply List.all_eq_true.mp",
        f"    simp only [buckets, List.all_cons, List.all_nil, {checks}, Bool.true_and]",
        "",
        "end Erdos151.Order67",
        "",
    ]
    return ROOT / f"{module}.lean", "\n".join(lines).encode()


def emit_numeric_shard(module, degree, i_s, i_n, name, witnesses, parts=()):
    neighbors = f"(atlasLevel{degree}Rows[{i_n}]?.getD #[])"
    data = ",\n    ".join(map(lean_witness, witnesses))
    lines = [f"import {part}" for part, _ in parts] + numeric_header(
        degree, "One batch of checked selected-row witnesses."
    )
    proof = (
        combine_checked_witnesses(
            name, [(f"[{entry}]", f"{entry}_checked") for _, entry in parts]
        )
        if parts
        else ["  decide +kernel"]
    )
    lines += [
        f"abbrev {name} : List ResidualRootTripleWidthWitness := [{data}]",
        "",
        f"theorem {name}_checked :",
        f"    residualRootTripleWidthWitnessCheckWithOptions 8 {degree} {neighbors}",
        f"      residualRootCommon{i_s} residualRootTouching{i_s} residualRootWidthOptions{i_s} {name} = true := by",
        *proof,
        "",
        "end Erdos151.Order67",
        "",
    ]
    return ROOT / f"{module}.lean", "\n".join(lines).encode()


def combine_checked_witnesses(name, shards):
    concatenated = " ++ ".join(values for values, _ in shards)
    checked = ", ".join(proof for _, proof in shards)
    return [
        f"  rw [show {name} = {concatenated} from rfl]",
        "  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,",
        f"    {checked}, Bool.true_and]",
    ]


def emit_forty_nine_permutations(level):
    indices = allowed_indices(level)
    for start in range(0, len(indices), 5):
        lines = [
            "import Order67ResidualRootOrbit",
            "import Order67TriangleFreeAtlasEightLevel6",
            "",
            "/-! Checked relabelings of the six root neighbors. -/",
            "namespace Erdos151.Order67",
            "",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 100000",
            "",
        ]
        for i in indices[start : start + 5]:
            names = ",\n    ".join(
                f"ResidualRootOrbit.permutationOfArray #{list(perm)}"
                for perm in neighbor_automorphisms(tuple(level[i]))
            )
            lines += [
                f"abbrev fifteenFortyNinePermutations{i} : List (Fin 6 → Fin 6) := [{names}]",
                "",
                f"theorem fifteen_forty_nine_permutations{i}_checked :",
                f"    fifteenFortyNinePermutations{i}.all",
                f"      (ResidualRootOrbit.permCheck (atlasLevel6Rows[{i}]?.getD #[])) = true := by",
                "  decide +kernel",
                "",
            ]
        lines += ["end Erdos151.Order67", ""]
        module = f"Order67ResidualFifteenFortyNinePermutations{start}"
        yield ROOT / f"{module}.lean", "\n".join(lines).encode()


def emit_sources(cases, order, edge_limit=None, orbit_routes=None):
    levels = json.loads(ATLAS.read_bytes())["levels"]
    degree = order - SIDE_SIZE - 1
    count_n = len(levels[degree])
    _, limit = density_interval(order, edge_limit)
    order_name = "Fourteen" if order == 14 else "Fifteen"
    order_word = order_name.lower()
    case_name = "FifteenFortyNine" if limit == 49 else order_name
    case_word = "fifteen_forty_nine" if limit == 49 else order_word
    prefix = f"Order67Residual{case_name}Triple"
    model_module = (
        f"{prefix}Model" if limit == 49 else "Order67ResidualFifteenTripleModel"
    )
    candidate_widths = f"residual{case_name}TripleWidths"
    witness_group = f"{case_name[0].lower()}{case_name[1:]}TripleWitnesses"
    cut_exclusion = f"residual_{case_word}_triple_cut_exclusion"
    atlas_good = f"residualAtlasGood{degree}"
    weight_limit = 16 if order == 14 else (14 if limit == 49 else 25)
    yield emit_width_options(levels)
    orbit_modules = []
    if limit == 49:
        for path, source in emit_forty_nine_permutations(levels[degree]):
            orbit_modules.append(path.stem)
            yield path, source
    outside_indices = []
    for i_s, pairs in groupby(cases, key=lambda case: case[0]):
        outside_indices.append(i_s)
        pairs = list(pairs)
        parts = []
        outside = f"(atlasLevel8Rows[{i_s}]?.getD #[])"
        for part_index, part in enumerate(numeric_parts(pairs, weight_limit), start=1):
            module = f"{prefix}S{i_s}Part{part_index}"
            parts.append(module)
            lines = numeric_header(
                degree,
                "Checked selected-row certificates for one group of rooted cuts.",
            )
            for _, i_n, _, witnesses in part:
                name = f"{witness_group}{i_s}_{i_n}"
                neighbors = f"(atlasLevel{degree}Rows[{i_n}]?.getD #[])"
                data = ",\n    ".join(map(lean_witness, witnesses))
                proof = ["  decide +kernel"]
                if limit == 48 and (order, i_s, i_n) in BUCKETED_PAIRS:
                    options = width_options(levels[SIDE_SIZE][i_s])
                    names = []
                    for index, witness in enumerate(witnesses):
                        path, source = emit_bucket_witness(
                            i_s, i_n, index, witness, options
                        )
                        yield path, source
                        lines.insert(0, f"import {path.stem}")
                        names.append(f"fifteenTripleWitness{i_s}_{i_n}_{index}")
                    proof = combine_checked_witnesses(
                        name, [(f"[{entry}]", f"{entry}_checked") for entry in names]
                    )
                elif (
                    (limit == 48 and i_s == 215 and part_index >= 2)
                    or (order == 14 and len(witnesses) >= 7)
                    or (limit == 49 and len(witnesses) > 4)
                ):
                    shards = []
                    for start in range(0, len(witnesses), 4):
                        entry = f"{name}Shard{start}"
                        shard_witnesses = witnesses[start : start + 4]
                        bucket_parts = []
                        if (
                            limit == 49
                            and (i_s, i_n, start) in BUCKETED_FORTY_NINE_SHARDS
                        ):
                            options = width_options(levels[SIDE_SIZE][i_s])
                            for index, witness in enumerate(shard_witnesses, start):
                                path, source = emit_bucket_witness(
                                    i_s, i_n, index, witness, options, limit
                                )
                                yield path, source
                                bucket_parts.append(
                                    (
                                        path.stem,
                                        f"fifteenFortyNineTripleWitness{i_s}_{i_n}_{index}",
                                    )
                                )
                        path, source = emit_numeric_shard(
                            f"{prefix}S{i_s}N{i_n}Shard{start}",
                            degree,
                            i_s,
                            i_n,
                            entry,
                            shard_witnesses,
                            bucket_parts,
                        )
                        yield path, source
                        lines.insert(0, f"import {path.stem}")
                        shards.append(entry)
                    if len(shards) == 1:
                        proof = [f"  exact {shards[0]}_checked"]
                    elif shards:
                        proof = combine_checked_witnesses(
                            name, [(entry, f"{entry}_checked") for entry in shards]
                        )
                lines.extend(
                    [
                        f"abbrev {name} : List ResidualRootTripleWidthWitness := [{data}]",
                        "",
                        f"theorem {case_word}_triple_witnesses_checked_{i_s}_{i_n} :",
                        f"    residualRootTripleWidthWitnessCheckWithOptions 8 {degree} {neighbors}",
                        f"      residualRootCommon{i_s} residualRootTouching{i_s} residualRootWidthOptions{i_s} {name} = true := by",
                        *proof,
                        "",
                    ]
                )
            lines += ["end Erdos151.Order67", ""]
            yield ROOT / f"{module}.lean", "\n".join(lines).encode()

        lines = [
            f"import {model_module}",
            *(f"import {part}" for part in orbit_modules),
            *(f"import {part}" for part in parts),
            "",
            "/-! Coverage and exclusion for one nonneighbor atlas graph. -/",
            "namespace Erdos151.Order67",
            "",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 100000",
            "",
        ]
        for _, i_n, _, _ in pairs:
            neighbors = f"(atlasLevel{degree}Rows[{i_n}]?.getD #[])"
            current = f"{witness_group}{i_s}_{i_n}"
            if limit == 49:
                previous = f"fifteenTripleWitnesses{i_s}_{i_n}"
                lines += [
                    f"private theorem combinedChecked{i_n} :",
                    f"    residualRootTripleWidthWitnessCheckWithOptions 8 6 {neighbors}",
                    f"      residualRootCommon{i_s} residualRootTouching{i_s} residualRootWidthOptions{i_s}",
                    f"      ({previous} ++ {current}) = true := by",
                    "  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,",
                    f"    fifteen_triple_witnesses_checked_{i_s}_{i_n}, {case_word}_triple_witnesses_checked_{i_s}_{i_n}, Bool.true_and]",
                    "",
                    f"private theorem covered{i_n} :",
                    f"    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations{i_n}",
                    f"      ({previous} ++ {current}) ({candidate_widths} {outside} {neighbors})",
                    f"      {orbit_routes[i_s, i_n]} = true := by",
                    "  decide +kernel",
                    "",
                ]
            else:
                lines += [
                    f"private theorem covered{i_n} :",
                    f"    ({candidate_widths} {outside} {neighbors}).all",
                    f"      (fun widths => residualRootTripleWidthCovered widths {current}) = true := by",
                    "  decide +kernel",
                    "",
                ]
        neighbors = f"(atlasLevel{degree}Rows[iN.val]?.getD #[])"
        branches = " | ".join(["hIndex"] * len(pairs))
        lines.extend(
            [
                f"theorem residual_{case_word}_triple_cuts_{i_s} (iN : Fin {count_n}) (hN : iN.val ∈ {atlas_good})",
                "    {masks : Nat → Nat}",
                f"    (model : ResidualRootCutModel 8 {degree} {outside} {neighbors}",
                f"      (residualRootEdgeBudget 8 {degree} {outside} {neighbors} {limit}) masks)",
                f"    (hCols : ResidualRootTripleColumns 8 {degree} {neighbors} masks)",
                f"    (hWidth : ((List.range {degree}).map fun i => residualRootMaskCard 8 (masks i)) ∈",
                f"      {candidate_widths} {outside} {neighbors}) : False := by",
                f"  simp only [{atlas_good}, List.mem_cons, List.not_mem_nil, or_false] at hN",
                f"  rcases hN with {branches}",
                "  all_goals simp only [hIndex] at model hCols hWidth",
            ]
        )
        for _, i_n, _, _ in pairs:
            if limit == 49:
                lines += [
                    "  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols",
                    f"      residual_root_pair_tables_{i_s} residual_root_width_options_{i_s} _ _",
                    f"      fifteen_forty_nine_permutations{i_n}_checked",
                    f"      (ResidualRootOrbit.width_routes_covered_of_mem covered{i_n} hWidth) combinedChecked{i_n}",
                ]
            else:
                lines += [
                    "  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols",
                    f"      residual_root_pair_tables_{i_s} residual_root_width_options_{i_s} _",
                    f"      (List.all_eq_true.mp covered{i_n} _ hWidth) {case_word}_triple_witnesses_checked_{i_s}_{i_n}",
                ]
        lines += ["", "end Erdos151.Order67", ""]
        yield (
            ROOT / f"{prefix}S{i_s}.lean",
            "\n".join(lines).encode(),
        )

    branches = " | ".join(["hIndex"] * len(outside_indices))
    lines = [
        *(f"import {prefix}S{i_s}" for i_s in outside_indices),
        "",
        f"/-! The {order_word}-vertex density bound from the checked independent-triple cuts. -/",
        "namespace Erdos151.Order67",
        "",
        "open Finset SimpleGraph",
        "",
        "set_option maxRecDepth 100000 in",
        f"theorem {cut_exclusion} : Residual{case_name}TripleCutExclusion := by",
        f"  simp only [Residual{case_name}TripleCutExclusion, ResidualRootTripleCutExclusion]",
        "  intro iS iN hS hN masks model hCols hWidth",
        "  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS",
        f"  rcases hS with {branches}",
        "  all_goals simp only [hIndex] at model hCols hWidth",
        *[
            f"  · exact residual_{case_word}_triple_cuts_{i_s} iN hN model hCols hWidth"
            for i_s in outside_indices
        ],
        "",
        f"theorem residual_{order_word}_edges_ge_{limit + 1} {{G : SimpleGraph (Fin {order})}} [DecidableRel G.Adj]",
        f"    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : {limit + 1} ≤ G.edgeFinset.card :=",
        f"  residual_{order_word}_edges_ge_{limit + 1}_of_checked_triple_cuts hG hGc {cut_exclusion}",
        "",
        "end Erdos151.Order67",
        "",
    ]
    yield (
        ROOT / f"{prefix}Certificate.lean",
        "\n".join(lines).encode(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, choices=DENSITY_INTERVALS, default=15)
    parser.add_argument("--edge-limit", type=int, choices=(40, 48, 49))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--emit-json", action="store_true", help="Emit the canonical witness data"
    )
    mode.add_argument(
        "--emit-lean", action="store_true", help="Write the Lean certificate files"
    )
    mode.add_argument(
        "--check",
        action="store_true",
        help="Verify the checked-in Lean certificate files",
    )
    args = parser.parse_args()
    try:
        density_interval(args.order, args.edge_limit)
    except ValueError as error:
        parser.error(str(error))
    levels = json.loads(ATLAS.read_bytes())["levels"]
    cases = list(build_cases(levels, args.order, args.edge_limit))
    routes = None
    if args.edge_limit == 49:
        previous = list(build_cases(levels, 15))
        cases, (raw, orbits, reused), routes = select_forty_nine_witnesses(
            levels, previous, cases
        )
        if not args.emit_json:
            print(f"{raw} widths in {orbits} orbits, {reused} with previous witnesses")
    if args.emit_json:
        print(json.dumps(cases, separators=(",", ":")))
    elif args.emit_lean or args.check:
        for path, source in emit_sources(cases, args.order, args.edge_limit, routes):
            write_or_check(path, source, args.check)
        print(
            f"{sum(case[2] for case in cases)} width profiles and {sum(len(case[3]) for case in cases)} witnesses"
        )
    else:
        for i_s, i_n, count, witnesses in cases:
            hard = sum(bool(triples) for _, _, triples in witnesses)
            print(i_s, i_n, count, len(witnesses), hard)


if __name__ == "__main__":
    main()
