"""Generate integer certificates for the sparse (4,5) root widths."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import lcm

from scipy.optimize import linprog

from Order67ResidualRootCertificates import (
    ATLAS,
    ROOT,
    edge_count,
    has_edge,
    write_or_check,
)


EDGE_LIMITS = {19: 55, 20: 62, 21: 71, 22: 81, 23: 89}
NONNEIGHBOR_FLOORS = {
    19: {3: 48, 4: 39, 5: 33},
    20: {3: 56, 4: 48, 5: 39, 6: 33},
    21: {3: 68, 4: 56, 5: 48, 6: 41},
    22: {4: 68, 5: 56, 6: 49, 7: 41},
    23: {5: 68, 6: 56, 7: 48},
}


def width_certificate(neighbors, side, budget):
    degree = len(neighbors)
    indices = range(degree)
    lower = [max(0, degree - 1 - row.bit_count()) for row in neighbors]
    upper = [12 - row.bit_count() for row in neighbors]
    constraints = [
        (group, side - missed)
        for size, missed in ((2, 8), (3, 3), (4, 0))
        for group in combinations(indices, size)
        if all(not has_edge(neighbors, i, j) for i, j in combinations(group, 2))
    ]
    result = linprog(
        [1] * degree,
        A_ub=[[-int(i in group) for i in indices] for group, _ in constraints] or None,
        b_ub=[-floor for _, floor in constraints] or None,
        bounds=list(zip(lower, upper)),
        method="highs",
    )
    if not result.success:
        raise ValueError(f"Linear program failed for {neighbors}")

    def coefficient(x):
        return Fraction(float(x)).limit_denominator(360)

    lower_coefficients = [
        ((i,), lower[i], coefficient(value))
        for i, value in enumerate(result.lower.marginals)
    ]
    lower_coefficients.extend(
        (group, floor, coefficient(-value))
        for (group, floor), value in zip(constraints, result.ineqlin.marginals)
    )
    positive_lower = [(group, floor, x) for group, floor, x in lower_coefficients if x]
    upper_coefficients = [coefficient(-value) for value in result.upper.marginals]
    scale = lcm(
        *(x.denominator for _, _, x in positive_lower),
        *(x.denominator for x in upper_coefficients),
    )
    terms = [(int(scale * x), group, floor) for group, floor, x in positive_lower]
    upper_weights = [int(scale * x) for x in upper_coefficients]
    if any(a < 0 for a, _, _ in terms) or any(a < 0 for a in upper_weights):
        raise ValueError(f"Negative coefficient for {neighbors}")
    for i in indices:
        if sum(a for a, group, _ in terms if i in group) > scale + upper_weights[i]:
            raise ValueError(
                f"Invalid weighted width coefficient at {i} for {neighbors}"
            )
    certified_floor = sum(a * floor for a, _, floor in terms)
    certified_ceiling = scale * budget + sum(
        a * u for a, u in zip(upper_weights, upper)
    )
    if certified_ceiling >= certified_floor:
        raise ValueError(f"Certificate does not exclude the budget for {neighbors}")
    return scale, [(a, group) for a, group, _ in terms], upper_weights


def build_certificate_tables(levels, order):
    limit = EDGE_LIMITS[order]
    tables = {}
    for degree, floor in NONNEIGHBOR_FLOORS[order].items():
        side = order - 1 - degree
        cases = []
        for neighbors in levels[degree]:
            independent_five = next(
                (
                    group
                    for group in combinations(range(degree), 5)
                    if all(
                        not has_edge(neighbors, i, j) for i, j in combinations(group, 2)
                    )
                ),
                None,
            )
            if independent_five is not None:
                cases.append(("independent", independent_five))
            else:
                certificate = width_certificate(
                    neighbors,
                    side,
                    max(0, limit - degree - floor - edge_count(neighbors)),
                )
                cases.append(("width", certificate))
        tables[degree] = cases
    return tables


def lean_set(indices):
    return "{" + ", ".join(map(str, indices)) + "}"


def lean_obstruction(case):
    kind, value = case
    if kind == "independent":
        return f".independent {lean_set(value)}"
    scale, terms, upper = value
    weighted = ", ".join(
        f"({weight}, {lean_set(indices)})" for weight, indices in terms
    )
    return f".width ⟨{scale}, [{weighted}], #{upper}⟩"


def emit_sources(tables, order):
    limit = EDGE_LIMITS[order]
    imports = []
    chunks_by_degree = {}
    for degree_key, cases in tables.items():
        degree = int(degree_key)
        floor = NONNEIGHBOR_FLOORS[order][degree]
        side = order - 1 - degree
        chunks = []
        for start in range(0, len(cases), 16):
            block = cases[start : start + 16]
            count = len(block)
            tag = f"{degree}_{start}"
            module = f"Order67FourFiveWidth{order}D{degree}Block{start}"
            data = f"widthObstructions{order}_{tag}"
            check = f"four_five_width_obstructions_{order}_{tag}_checked"
            chunks.append((start, count, data, check))
            imports.append(f"import {module}")
            entries = ",\n    ".join(map(lean_obstruction, block))
            lines = [
                "import Order67FourFiveWidthCheck",
                f"import Order67TriangleFreeAtlasEightLevel{degree}",
                "",
                "/-! Checked width inequalities for a block of triangle-free atlas graphs. -/",
                "namespace Erdos151.Order67",
                "",
                "set_option maxHeartbeats 0",
                "set_option maxRecDepth 10000",
                "",
                f"abbrev {data} : Array (FourFiveWidthObstruction {degree}) := #[{entries}]",
                "",
                f"theorem {check} : ∀ i : Fin {count},",
                f"    let neighbors := atlasLevel{degree}Rows[{start} + i.val]?.getD #[]",
                f"    fourFiveWidthObstructionCheck {side} {degree} (fourFiveRootWidthBudget {degree} {floor} {limit} neighbors)",
                f"      neighbors ({data}[i.val]?.getD (.independent ∅)) = true := by",
                "  decide +kernel",
                "",
                "end Erdos151.Order67",
                "",
            ]
            yield ROOT / f"{module}.lean", "\n".join(lines).encode()
        chunks_by_degree[degree] = chunks

    lines = imports + [
        "",
        "/-! All triangle-free atlas links at the possible root degrees. -/",
        "namespace Erdos151.Order67",
        "",
    ]
    for degree, chunks in chunks_by_degree.items():
        floor = NONNEIGHBOR_FLOORS[order][degree]
        side = order - 1 - degree
        last = chunks[-1][0] + chunks[-1][1]
        lines.extend(
            [
                f"theorem four_five_width_obstruction_{order}_degree{degree} (i : Fin {last}) :",
                f"    let neighbors := atlasLevel{degree}Rows[i.val]?.getD #[]",
                f"    ∃ obstruction, fourFiveWidthObstructionCheck {side} {degree}",
                f"      (fourFiveRootWidthBudget {degree} {floor} {limit} neighbors) neighbors obstruction = true := by",
            ]
        )
        for start, count, data, check in chunks:
            prefix = "    " if start + count < last else "  "
            if start + count < last:
                lines.extend(
                    [
                        f"  by_cases h{start} : i.val < {start + count}",
                        f"  · have hUpper := h{start}",
                    ]
                )
            else:
                lines.append(f"{prefix}have hUpper := i.isLt")
            lines.extend(
                [
                    f"{prefix}let j : Fin {count} := ⟨i.val - {start}, by omega⟩",
                    f"{prefix}have hj : {start} + j.val = i.val := by dsimp [j]; omega",
                    f"{prefix}refine ⟨{data}[j.val]?.getD (.independent ∅), ?_⟩",
                    f"{prefix}simpa only [hj] using {check} j",
                ]
            )
        lines.append("")
    lines += ["end Erdos151.Order67", ""]
    yield (
        ROOT / f"Order67FourFiveWidth{order}Certificates.lean",
        "\n".join(lines).encode(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, choices=EDGE_LIMITS, default=23)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--emit-json", action="store_true", help="Emit canonical certificate data"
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
    tables = build_certificate_tables(
        json.loads(ATLAS.read_bytes())["levels"], args.order
    )
    if args.emit_json:
        print(json.dumps(tables, separators=(",", ":")))
    elif args.emit_lean or args.check:
        for path, source in emit_sources(tables, args.order):
            write_or_check(path, source, args.check)
        print(
            f"Checked {sum(map(len, tables.values()))} atlas graph certificate entries"
        )
    else:
        for degree, cases in tables.items():
            print(f"Root degree {degree}: {len(cases)} integer certificates")


if __name__ == "__main__":
    main()
