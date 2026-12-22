"""Apply the audited discarded-low row relaxation to the seven-A projections."""

from collections import Counter
from itertools import groupby, permutations, product
from json import dumps
from sys import argv

import Order67FourteenHighElevenEightARows as ROWS
import Order67FourteenHighElevenSevenAHigh as HIGH


A, D, W = HIGH.A, HIGH.D, HIGH.W
A_MASK = ROWS.mask(A)


def colored_key(graph, a_mask, d_vertices):
    best = None
    for order in ROWS.a_orders(graph, a_mask):
        a_masks = {
            d: ROWS.mask(i for i, a in enumerate(order) if graph[d] & (1 << a))
            for d in d_vertices
        }
        sorted_d = sorted(d_vertices, key=a_masks.__getitem__)
        prefix = tuple(a_masks[d] for d in sorted_d)
        if best is not None and prefix > best[:len(d_vertices)]:
            continue
        # The first part of the key is minimized by sorting the A-neighbor masks.
        groups = [tuple(group) for _, group in groupby(sorted_d, a_masks.__getitem__)]
        for blocks in product(*(permutations(group) for group in groups)):
            d_order = sum(blocks, ())
            d_masks = tuple(
                ROWS.mask(i for i, e in enumerate(d_order) if graph[d] & (1 << e))
                for d in d_order
            )
            w_masks = sorted(
                ROWS.mask(i for i, d in enumerate(d_order) if graph[w] & (1 << d))
                for w in W
            )
            label = (*prefix, *d_masks, *w_masks)
            if best is None or label < best:
                best = label
    return best


def main(solver_name="cadical195"):
    projections = HIGH.replay()
    representatives = {}
    for row in projections:
        key = row["first_d"], row["shape"], colored_key(row["graph"], A_MASK, D)
        representatives.setdefault(key, row)
    normalization_counts = Counter((key[0], key[1]) for key in representatives)
    expected = {
        (3, "C4+P2+P1"): 7,
        (3, "C4+P3"): 3,
        (3, "C6+P1"): 2,
        (3, "P3+P2+P2"): 6,
        (3, "P3+P3+P1"): 9,
        (3, "P4+P2+P1"): 8,
        (3, "P4+P3"): 10,
        (3, "P5+P1+P1"): 2,
        (3, "P5+P2"): 10,
        (3, "P6+P1"): 7,
        (3, "P7"): 3,
        (4, "C4+P1+P1+P1"): 9,
        (4, "P3+P3+P1"): 10,
        (4, "P5+P1+P1"): 10,
    }
    if normalization_counts != expected:
        raise RuntimeError("Unexpected counts of colored representatives")
    print("representatives", dumps(sorted(normalization_counts.items())), flush=True)
    unsat = Counter()
    for index, row in enumerate(representatives.values()):
        screen = ROWS.RowScreen(row["graph"], row["aprobes"], A_MASK)
        screen.incidence_bounds()
        screen.a_probes(row["aprobes"])
        screen.t_probes(row["tprobes"])
        key = row["first_d"], row["shape"]
        if screen.solve(solver_name) is not False:
            raise RuntimeError(f"Unexcluded row formula {index + 1} ({key})")
        unsat[key] += 1
    print("UNSAT", dumps(sorted(unsat.items())), flush=True)


if __name__ == "__main__":
    main(*argv[1:])
