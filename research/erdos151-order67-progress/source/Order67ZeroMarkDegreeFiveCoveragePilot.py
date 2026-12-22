"""Block checked rooted orbits after the global and root-P optimistic screens."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedD import receipt_records
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67FourteenHighMaxTenZeroMarkNoD import (
    geometry,
    load_native,
    native_domains,
    outside_automorphism_tables,
)

GROUP = 250
OLD = range(5)
OUTSIDE = range(5, 13)
ROOT = 13
HIGH = range(14)
ROOT_RANKS = {
    (5, 0): 10,
    (4, 2): 4,
    (5, 1): 5,
    (5, 2): 5,
    (4, 4): 0,
    (5, 3): 1,
    (5, 4): 1,
}
CAPS = (7, 7, 7, 6, 5, 5)
EXPECTED_SHA256 = "f5b707c0c64cb97a24458105ebd8df5b9e5d47e4e45204831e688431e4baeffb"


class CoverageCNF:
    def __init__(self, outside):
        self.pool = IDPool()
        self.edge_bits = {i: {j: self.pool.id() for j in OUTSIDE} for i in OLD}
        self.clauses = []
        self.true = self.pool.id()
        self.clauses.append([self.true])
        self.edges = [[-self.true] * len(HIGH) for _ in HIGH]
        for i in OLD:
            self.set_edge(i, ROOT, self.true)
            for j, edge in self.edge_bits[i].items():
                self.set_edge(i, j, edge)
        for i, j in combinations(OUTSIDE, 2):
            if outside[i - 5] & (1 << (j - 5)):
                self.set_edge(i, j, self.true)
                for row in self.edge_bits.values():
                    self.clauses.append([-row[i], -row[j]])
        self.add_degree_caps()
        self.sort_old_masks()
        self.global_support = self.support()
        self.at_most(self.global_support, 12)
        self.at_most([-v for v in self.global_support], 8)
        self.at_most(self.cost_terms(self.global_support), 4)
        self.root_support = self.support()
        self.clauses.append([-self.root_support[ROOT]])
        terms = self.cost_terms(self.root_support, omitted_center=ROOT)
        ranks = []
        for (p, a), budget in ROOT_RANKS.items():
            rank = self.pool.id()
            ranks.append(rank)
            self.equals_count([self.root_support[v] for v in OLD], p, rank)
            self.equals_count([self.root_support[v] for v in OUTSIDE], a, rank)
            self.at_most(terms, budget, rank)
        self.clauses.append(ranks)

    def set_edge(self, i, j, lit):
        self.edges[i][j] = lit
        self.edges[j][i] = lit

    def at_most(self, literals, bound, guard=None):
        bound -= literals.count(self.true)
        variable = [lit for lit in literals if abs(lit) != self.true]
        if bound < 0:
            clauses = [[]]
        elif bound >= len(variable):
            return
        else:
            clauses = CardEnc.atmost(
                lits=variable, bound=bound, vpool=self.pool, encoding=EncType.seqcounter
            ).clauses
        if guard is not None:
            clauses = [[-guard, *clause] for clause in clauses]
        self.clauses.extend(clauses)

    def equals_count(self, literals, count, guard):
        self.at_most(literals, count, guard)
        self.at_most([-lit for lit in literals], len(literals) - count, guard)

    def and_gate(self, *literals):
        if -self.true in literals:
            return -self.true
        variable = [lit for lit in literals if lit != self.true]
        if not variable:
            return self.true
        if len(variable) == 1:
            return variable[0]
        flag = self.pool.id()
        self.clauses.append([flag, *(-lit for lit in variable)])
        self.clauses.extend([-flag, lit] for lit in variable)
        return flag

    def threshold(self, literals, count):
        count -= literals.count(self.true)
        variable = [lit for lit in literals if abs(lit) != self.true]
        if count <= 0:
            return self.true
        if count > len(variable):
            return -self.true
        flag = self.pool.id()
        self.at_most([-lit for lit in variable], len(variable) - count, flag)
        self.at_most(variable, count - 1, -flag)
        return flag

    def add_degree_caps(self):
        self.degree_flags = []
        for edges in self.edges:
            self.at_most(edges, 5)
            self.degree_flags.append((self.threshold(edges, 3), self.threshold(edges, 4)))

    def sort_old_masks(self):
        for i in range(len(OLD) - 1):
            equal_prefix = self.true
            for j in reversed(OUTSIDE):
                x, y = self.edge_bits[i][j], self.edge_bits[i + 1][j]
                self.clauses.append([-equal_prefix, -x, y])
                equal = self.pool.id()
                self.clauses.extend(
                    ([-equal, -x, y], [-equal, x, -y], [equal, -x, -y], [equal, x, y])
                )
                equal_prefix = self.and_gate(equal_prefix, equal)

    def support(self):
        chosen = [self.pool.id() for _ in HIGH]
        for i, j in combinations(HIGH, 2):
            edge = self.edges[i][j]
            if edge == self.true:
                self.clauses.append([-chosen[i], -chosen[j]])
            elif edge != -self.true:
                self.clauses.append([-chosen[i], -chosen[j], -edge])
        return chosen

    def cost_terms(self, chosen, omitted_center=None):
        terms = []
        for v, flags in enumerate(self.degree_flags):
            terms.extend(self.and_gate(chosen[v], flag) for flag in flags)
            if v == omitted_center:
                continue
            hits = [self.and_gate(chosen[u], self.edges[v][u]) for u in HIGH]
            for threshold in (1, 2):
                terms.append(self.and_gate(-chosen[v], -self.threshold(hits, threshold)))
        return terms

    def decode(self, model):
        return tuple(
            sum(1 << (j - 5) for j, bit in row.items() if bit in model)
            for row in self.edge_bits.values()
        )

    def block(self, pattern):
        return [
            -bit if mask & (1 << (j - 5)) else bit
            for mask, row in zip(pattern, self.edge_bits.values(), strict=True)
            for j, bit in row.items()
        ]


def independent(graph, mask):
    return all(not mask & (1 << v) or not graph[v] & mask for v in range(len(graph)))


def orbit(pattern, tables):
    return sorted({tuple(sorted(table[mask] for mask in pattern)) for table in tables})


def checked_outside_tables(outside):
    tables = tuple(outside_automorphism_tables(outside))
    for table in tables:
        images = [table[1 << i] for i in range(len(outside))]
        assert sorted(images) == [1 << i for i in range(len(outside))]
        for mask, image in enumerate(table):
            assert image == sum(bit for i, bit in enumerate(images) if mask & (1 << i))
        assert all(
            table[row] == outside[images[i].bit_length() - 1] for i, row in enumerate(outside)
        )
    return tables


def checked_witness(graph, assignment, support, *, root=False):
    chosen = {v for v, lit in enumerate(support) if lit in assignment}
    mask = sum(1 << v for v in chosen)
    assert independent(graph, mask)
    deficit = sum(7 - CAPS[graph[v].bit_count()] for v in chosen)
    outside = set(HIGH) - chosen
    if root:
        assert ROOT not in chosen
        outside.remove(ROOT)
        budget = ROOT_RANKS[(len(chosen.intersection(OLD)), len(chosen.intersection(OUTSIDE)))]
    else:
        assert 6 <= len(chosen) <= 12
        budget = 4
    shortage = sum(max(0, 2 - (graph[v] & mask).bit_count()) for v in outside)
    assert deficit + shortage <= budget
    return {"support": sorted(chosen), "deficit": deficit, "shortage": shortage}


def native_differential(outside, tables, native):
    project, _ = load_native(native, root_p=True)
    legal = [mask for mask in range(256) if independent(outside, mask)]
    counters = Counter()
    survivors = set()
    for pattern in combinations_with_replacement(legal, len(OLD)):
        if any(tuple(sorted(table[mask] for mask in pattern)) < pattern for table in tables):
            continue
        counters["rooted_graphs"] += 1
        graph = geometry(outside, pattern)
        if max(row.bit_count() for row in graph) > 5:
            continue
        counters["bounded_graphs"] += 1
        stage, _ = native_domains(project, graph)
        if stage >= 1:
            survivors.add(pattern)
            counters["rank_gate"] += 1
        if stage >= 2:
            counters["domain_geometry"] += 1
    return counters, survivors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for the DIMACS and receipt")
    parser.add_argument("--native", type=Path, help="optional rooted Rust scanner library")
    args = parser.parse_args()
    census = Path(__file__).resolve().parent / "order67_zero_mark_degree_five_replay" / "h5-census.jsonl"
    outside = tuple(triangle_free_atlas(8)[GROUP])
    assert outside == (28, 224, 225, 225, 225, 30, 30, 30)
    tables = checked_outside_tables(outside)
    formula = CoverageCNF(outside)
    blockers = []
    models = {}
    with Solver(name="cadical195", bootstrap_with=formula.clauses) as solver:
        while solver.solve():
            assignment = set(solver.get_model())
            pattern = formula.decode(assignment)
            assert pattern == tuple(sorted(pattern))
            graph = geometry(outside, pattern)
            assert max(row.bit_count() for row in graph) <= 5
            images = orbit(pattern, tables)
            assert images[0] not in models
            models[images[0]] = dict(
                representative=images[0],
                model_pattern=pattern,
                orbit_images=len(images),
                global_witness=checked_witness(graph, assignment, formula.global_support),
                root_witness=checked_witness(graph, assignment, formula.root_support, root=True),
            )
            for image in images:
                clause = formula.block(image)
                solver.add_clause(clause)
                blockers.append(clause)
    expected = next(record for record in receipt_records(census) if record.get("group") == GROUP)
    expected_counts = expected["finished"]
    assert len(models) == expected_counts["maximum"] == 8
    counters = None
    if args.native is not None:
        counters, survivors = native_differential(outside, tables, args.native)
        assert set(models) == survivors
        assert tuple(counters[k] for k in ("rooted_graphs", "bounded_graphs", "rank_gate")) == (
            expected_counts["rooted"], expected_counts["max root"], expected_counts["maximum"]
        ) == (20707, 716, 8)
        assert counters["domain_geometry"] == expected_counts.get("refined", 0) == 0

    output = args.output
    output.mkdir(parents=True, exist_ok=True)
    cnf = CNF(from_clauses=[*formula.clauses, *blockers])
    with Solver(name="glucose42", bootstrap_with=cnf.clauses) as solver:
        assert not solver.solve()
    with (output / "coverage.cnf").open("w", newline="\n", encoding="ascii") as file:
        cnf.to_fp(file)
    digest = sha256((output / "coverage.cnf").read_bytes()).hexdigest()
    if digest != EXPECTED_SHA256:
        raise ValueError(f"DIMACS hash differs from the pinned output: {digest}")
    receipt = dict(
        group=GROUP,
        outside=outside,
        checked_automorphisms=len(tables),
        variables=cnf.nv,
        necessary_clauses=len(formula.clauses),
        image_blockers=len(blockers),
        independent_solver="glucose42 UNSAT",
        sha256=digest,
        native_differential=dict(counters) if counters is not None else None,
        native_archive=expected,
        orbit_representatives=[models[pattern] for pattern in sorted(models)],
    )
    result = json.dumps(receipt, indent=2) + "\n"
    (output / "receipt.json").write_text(result, encoding="ascii", newline="\n")
    print(f"{cnf.nv} variables, {len(cnf.clauses)} clauses, {len(models)} orbits, SHA-256 {digest}")


if __name__ == "__main__":
    main()
