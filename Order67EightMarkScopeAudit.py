"""Small Python non-vacuity checks for the fixed eight-mark graph profile.

This is an independent finite sanity check, not Lean theorem verification.
The graph witness and the support family witness serve different purposes;
neither is claimed to satisfy every premise of the exclusion theorem.
"""

import ast
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
NEIGHBORS = [
    {6, 7}, {3, 8}, {4, 9}, {1, 5, 10, 11}, {2, 5, 12, 13},
    {3, 4}, {0}, {0}, {1}, {2}, {3}, {3}, {4}, {4},
]
SPOKES = [7, 7, 7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8]
SOURCES = [3, 4, 6, 7, 8, 9, 10, 11]
WIDTHS = [8, 8, 7, 7, 7, 7, 7, 7]
SLOTS = [2, 2, 3, 3, 3, 3, 3, 3]
HIGHS = set(range(14))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_options():
    """Read the literal tables, and reject changes to their profile constants."""
    source = (ROOT / "Order67EightMarkFiniteBridge.lean").read_text()
    adjacency = source.split("def highNeighbors", 1)[1].split("def lowSpokes", 1)[0]
    parsed = [set(map(int, re.findall(r"\d+", rhs)))
              for rhs in re.findall(r"=>\s*\{([^}]+)\}", adjacency)]
    require(parsed == NEIGHBORS, "The fixed high graph has changed")
    source_cases = source.split("def source", 1)[1].split("def width", 1)[0]
    require(list(map(int, re.findall(r"=>\s*(\d+)", source_cases))) == SOURCES,
            "The terminal sources have changed")
    for name, following, expected in (
        ("lowSpokes", "cross", "if i.val = 3 ∨ i.val = 4 then 6 else if i.val < 6 then 7 else 8"),
        ("width", "slots", "if i.val < 2 then 8 else 7"),
        ("slots", "rawBound", "if i.val < 2 then 2 else 3"),
    ):
        body = source.split(f"def {name} ", 1)[1].split(f"def {following} ", 1)[0]
        require(" ".join(body.split(":=", 1)[1].split()) == expected,
                f"The fixed {name} definition has changed")
    section = source.split("def supportOptions", 1)[1].split("def maskOptions", 1)[0]
    options = [ast.literal_eval(line.split("=>", 1)[1].strip())
               for line in section.splitlines() if re.match(r"\s*\|", line)]
    require([len(row) for row in options] == [11, 11, 1, 1, 3, 3, 2, 2],
            "Unexpected support-table shape")
    return options


def profile_witness():
    """Build a triangle-free graph on 14 highs and 53 physical lows."""
    masks = [{4, 8}, {0}, {1}]
    remaining = SPOKES.copy()
    for mask in masks:
        for high in mask:
            remaining[high] -= 1
    while sum(remaining):
        left = max(range(14), key=lambda v: remaining[v])
        candidates = [v for v in range(14) if v != left and
                      v not in NEIGHBORS[left] and remaining[v] > 0]
        require(remaining[left] > 0 and candidates, "The deterministic pairing failed")
        right = max(candidates, key=lambda v: remaining[v])
        masks.append({left, right})
        remaining[left] -= 1
        remaining[right] -= 1
    require(len(masks) == 53, "Expected 53 physical lows")
    adjacency = [set(NEIGHBORS[v]) if v < 14 else set() for v in range(67)]
    for low, mask in enumerate(masks, 14):
        for high in mask:
            adjacency[low].add(high)
            adjacency[high].add(low)
    require(all(v not in adjacency[v] and all(v in adjacency[w] for w in adjacency[v])
                for v in range(67)), "The graph is not simple and symmetric")
    require(all(not adjacency[v] & adjacency[w]
                for v in range(67) for w in adjacency[v]), "A triangle exists")
    require([sum(w >= 14 for w in adjacency[v]) for v in range(14)] == SPOKES,
            "Incorrect low-spoke counts")
    require([len(adjacency[v]) for v in range(14)] ==
            [len(NEIGHBORS[v]) + SPOKES[v] for v in range(14)], "Incorrect high grades")
    require(all(len(adjacency[v]) <= 5 for v in range(14, 67)), "A low has too high a grade")
    require({4, 8} <= adjacency[14], "The common-low witness is missing")
    diameter_two = all(a == b or b in adjacency[a] or bool(adjacency[a] & adjacency[b])
                       for a in range(67) for b in range(67))
    return {
        "order": 67,
        "high_degrees": [len(adjacency[v]) for v in range(14)],
        "low_degree_counts": dict(sorted(Counter(len(adjacency[v]) for v in range(14, 67)).items())),
        "triangle_free_so_every_edge_is_bare": True,
        "common_low_of_highs_4_and_8": 14,
        "low_masks_in_vertex_order_14_through_66": [sorted(mask) for mask in masks],
        "diameter_at_most_two": diameter_two,
        "terminal_system_asserted": False,
    }


def raw(row, support):
    return 5 * (12 - WIDTHS[row]) + sum(len(NEIGHBORS[x]) + SPOKES[x] for x in support)


def center(row):
    return len(NEIGHBORS[SOURCES[row]]) + 12 - WIDTHS[row] - 2


def excess(row, support):
    return sum(max(0, len(support & NEIGHBORS[x]) - 2)
               for x in HIGHS - support - {SOURCES[row]})


def allowance(row, support):
    return max(0, raw(row, support) - 84 - center(row) - excess(row, support))


def terminal(row, support):
    return (
        len(support) == WIDTHS[row] and SOURCES[row] not in support and
        NEIGHBORS[SOURCES[row]] <= support and
        all(not support & NEIGHBORS[x] for x in support) and
        84 + center(row) + excess(row, support) <= raw(row, support) and
        84 + 12 - WIDTHS[row] + sum(8 - SPOKES[x] for x in support) +
        sum(max(0, 2 - len(support & NEIGHBORS[x])) for x in HIGHS - support - {SOURCES[row]})
        <= 60 + WIDTHS[row] + 28
    )


def support_witness(options):
    require(all(terminal(i, support) for i, row in enumerate(options) for support in row),
            "A listed support violates the mathematical Terminal conditions")
    compatible = [family for family in product(*options)
                  if all(SOURCES[j] not in family[i] or len(family[i] & family[j]) <=
                         SLOTS[j] + allowance(i, family[i]) for i in range(8) for j in range(8))]
    require(len(compatible) == 1, "Expected one family before the common-low restrictions")
    return {
        "support_option_counts": [len(row) for row in options],
        "all_listed_supports_pass_mathematical_terminal_conditions": True,
        "families_satisfying_all_directed_overlap_conditions": len(compatible),
        "unique_support_family": [sorted(support) for support in compatible[0]],
        "realization_as_terminals_in_the_graph_witness_asserted": False,
    }


def main():
    options = read_options()
    report = {
        "kind": "Python non-vacuity sanity checks; not Lean verification",
        "source_sha256": {name: sha256((ROOT / name).read_bytes()).hexdigest() for name in (
            "Order67EightMarkFiniteBridge.lean", "Order67EightMarkGraphBridge.lean")},
        "profile_witness": profile_witness(),
        "finite_support_witness": support_witness(options),
        "all_exclusion_theorem_premises_simultaneously_asserted": False,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
