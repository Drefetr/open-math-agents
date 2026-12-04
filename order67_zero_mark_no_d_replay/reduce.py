"""Reproduce an assumption-core reduction of an incidence blueprint."""

import argparse
import json
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

from Order67FourteenHighMaxTenOneIsolateDIncidence import (
    blueprint_groups,
    encode_dimacs,
    require_subblueprint,
)


def reduce_blueprint(blueprint):
    base, plain, requests = blueprint_groups(blueprint)
    groups = [[clause] for clause in plain]
    top = base
    for inputs, bound, guard in requests:
        counter = CardEnc.atmost(
            lits=inputs, bound=bound, top_id=top, encoding=EncType.seqcounter
        )
        top = max(top, counter.nv)
        clauses = counter.clauses if guard is None else [[-guard, *c] for c in counter.clauses]
        groups.append(clauses)

    first = top + 1
    selectors = range(first, first + len(groups))
    with Solver(name="cadical195") as solver:
        for selector, clauses in zip(selectors, groups, strict=True):
            for clause in clauses:
                solver.add_clause([-selector, *clause])
        if solver.solve(assumptions=list(selectors)):
            raise ValueError("The full incidence formula is satisfiable")
        core = sorted(solver.get_core())
        for selector in tuple(core):
            if selector in core:
                remaining = [other for other in core if other != selector]
                if not solver.solve(assumptions=remaining):
                    core = sorted(solver.get_core())

    plain_count = len(plain)
    reduced = {
        "base": base,
        "plain": [blueprint["plain"][i - first] for i in core if i < first + plain_count],
        "requests": [blueprint["requests"][i - first - plain_count]
                     for i in core if i >= first + plain_count],
    }
    require_subblueprint(blueprint, reduced)
    return reduced


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blueprint", type=Path)
    parser.add_argument("output", type=Path, help="directory for reduced blueprint and DIMACS")
    args = parser.parse_args()
    if args.blueprint.parent.resolve() == args.output.resolve():
        parser.error("Write to a separate output directory to preserve the full formula")
    blueprint = json.loads(args.blueprint.read_text(encoding="utf-8"))
    reduced = reduce_blueprint(blueprint)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / args.blueprint.name).write_bytes(
        (json.dumps(reduced, separators=(",", ":")) + "\n").encode("ascii")
    )
    (args.output / args.blueprint.with_suffix(".cnf").name).write_bytes(encode_dimacs(reduced))


if __name__ == "__main__":
    main()
