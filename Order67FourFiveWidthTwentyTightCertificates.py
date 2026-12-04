"""Generate the width obstructions for a twenty-vertex graph with at most 64 edges."""

import argparse
from itertools import combinations
import json

from Order67FourFiveWidthCertificates import (
    ATLAS,
    ROOT,
    edge_count,
    has_edge,
    lean_obstruction,
    width_certificate,
    write_or_check,
)


FLOORS = {3: 56, 4: 48, 5: 41, 6: 34}
OPEN_LINK = 33


def source_for_degree(levels, degree, floor):
    rows = levels[degree]
    side = 19 - degree
    limit = 66 if degree <= 4 else 64
    cases = []
    for index, neighbors in enumerate(rows):
        if degree == 6 and index == OPEN_LINK:
            cases.append(".independent ∅")
            continue
        independent = next(
            (
                group
                for group in combinations(range(degree), 5)
                if all(not has_edge(neighbors, i, j) for i, j in combinations(group, 2))
            ),
            None,
        )
        if independent is not None:
            certificate = ("independent", independent)
        else:
            budget = max(0, limit - degree - floor - edge_count(neighbors))
            certificate = ("width", width_certificate(neighbors, side, budget))
        cases.append(lean_obstruction(certificate))
    data = f"twentyTightDegree{degree}Obstructions"
    checker = f"twenty_tight_degree_{degree}_checks"
    nterm = f"(atlasLevel{degree}Rows[i.val]?.getD #[])"
    open_premise = f" i.val ≠ {OPEN_LINK} →" if degree == 6 else ""
    open_argument = f" (hi : i.val ≠ {OPEN_LINK})" if degree == 6 else ""
    term = f"{side} {degree} (fourFiveRootWidthBudget {degree} {floor} {limit} {nterm}) {nterm}"
    lines = [
        "import Order67FourFiveWidthCheck",
        f"import Order67TriangleFreeAtlasEightLevel{degree}",
        "",
        "/-! Width inequalities for a sparse twenty-vertex root. -/",
        "namespace Erdos151.Order67",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 10000",
        "",
        f"private abbrev {data} : Array (FourFiveWidthObstruction {degree}) := #[",
        "  " + ",\n  ".join(cases) + "]",
        "",
        f"private theorem {checker} : ∀ i : Fin {len(rows)},{open_premise}",
        f"    fourFiveWidthObstructionCheck {term}",
        f"      ({data}[i.val]?.getD (.independent ∅)) = true := by",
        "  decide +kernel",
        "",
        f"theorem four_five_twenty_tight_width_{degree} (i : Fin {len(rows)}){open_argument} :",
        f"    ∃ obstruction, fourFiveWidthObstructionCheck {term} obstruction = true :=",
        f"  ⟨_, {checker} i{' hi' if open_argument else ''}⟩",
        "",
        "end Erdos151.Order67",
        "",
    ]
    return "\n".join(lines).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    levels = json.loads(ATLAS.read_bytes())["levels"]
    for degree, floor in FLOORS.items():
        path = ROOT / f"Order67FourFiveWidthTwentyTightD{degree}.lean"
        write_or_check(path, source_for_degree(levels, degree, floor), args.check)


if __name__ == "__main__":
    main()
