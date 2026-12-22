"""Emit kernel replay modules from the archived order-18 RUP certificates."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


def clause_term(literals):
    entries = (f"({abs(literal) - 1}, {str(literal > 0).lower()})" for literal in literals)
    return "[" + ", ".join(entries) + "]"


def checked_text(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Hash mismatch for {path.name}")
    return data.decode("ascii")


def write_source(path, source):
    data = source.encode("utf-8")
    if not path.is_file() or path.read_bytes() != data:
        path.write_bytes(data)


def read_formula(text, variables, count):
    header, *rows = text.splitlines()
    if header.split() != ["p", "cnf", str(variables), str(count)] or len(rows) != count:
        raise ValueError("DIMACS header does not match the case manifest")
    formula = []
    for row in rows:
        literals = [int(token) for token in row.split()]
        if not literals or literals[-1] != 0 or any(not 0 < abs(lit) <= variables for lit in literals[:-1]):
            raise ValueError("Invalid DIMACS clause")
        formula.append(literals[:-1])
    return formula


def read_rup_trace(text, initial_size, variables):
    steps = []
    identifiers = {i + 1: i for i in range(initial_size)}
    for row in text.splitlines():
        fields = row.split()
        if fields[1] == "d":
            continue
        identifier, *payload = (int(field) for field in fields)
        end = payload.index(0)
        target = payload[:end]
        if identifier in identifiers or payload[-1] != 0 or any(abs(lit) > variables for lit in target):
            raise ValueError("Invalid LRAT addition")
        references = payload[end + 1:-1]
        if any(ref not in identifiers for ref in references):
            raise ValueError("The trace has a forward reference or a RAT addition")
        steps.append((target, [identifiers[ref] for ref in references]))
        identifiers[identifier] = initial_size + len(steps) - 1
    if not steps or steps[-1][0]:
        raise ValueError("The final trace step must derive the empty clause")
    return steps


def emit_case(directory, module, formula, steps, block_size):
    namespace = f"Erdos151.Order67.{module}"
    clauses = ",\n  ".join(clause_term(row) for row in formula)
    proof = ",\n  ".join(f"⟨{clause_term(clause)}, {hints}⟩" for clause, hints in steps)
    data = f'''import Order67RupTrace

/-! The clause array and derived RUP steps for one archived crossing formula. -/
namespace {namespace}

set_option maxRecDepth 100000

def formula : Std.Sat.CNF Nat := ⟨#[
  {clauses}]⟩

def proof : Array RupStep := #[
  {proof}]

end {namespace}
'''
    write_source(directory / f"{module}Data.lean", data)

    blocks = [(start, min(block_size, len(steps) - start)) for start in range(0, len(steps), block_size)]
    checks = "\n".join(
        f"private theorem block{j} : (List.range' {start} {size}).all (rupStepCheck formula proof) = true := by\n"
        "  decide +kernel\n"
        for j, (start, size) in enumerate(blocks)
    )
    coverage = []
    for j, (start, size) in enumerate(blocks):
        line = f"exact List.all_eq_true.mp block{j} i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)"
        if j + 1 < len(blocks):
            coverage.append(f"  by_cases h{j} : i < {start + size}\n  · {line}")
        else:
            coverage.append(f"  {line}")
    steps_source = f'''import {module}Data
import Lean.Elab.Tactic.Omega

/-! Kernel replay of the archived reverse-unit additions. -/
namespace {namespace}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

{checks}
theorem unsat : formula.Unsat := by
  refine rup_trace_unsat (proof := proof) ?_ {len(steps) - 1} (by decide +kernel) rfl
  intro i hi
  change i < {len(steps)} at hi
{chr(10).join(coverage)}

end {namespace}
'''
    write_source(directory / f"{module}Steps.lean", steps_source)


def emit_plain_proof(output, exterior, rows, split):
    module = f"Order67FourFiveEighteenRup{exterior}Plain"
    source = f'''import Order67FourFiveEighteenFormulaParts
import Order67FourFiveEighteenRup{exterior}_0Data

/-! Check the plain projected clauses shared by the three width profiles. -/
namespace Erdos151.Order67.{module}

def far : Array Nat := #{rows}
def plainSize : Nat := {split}

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option pp.maxSteps 1000

theorem plain_correct : (eighteenCutPlainParts far).flatten =
    Order67FourFiveEighteenRup{exterior}_0.formula.clauses.toList.take plainSize := by
  decide +kernel

end Erdos151.Order67.{module}
'''
    write_source(output / f"{module}.lean", source)


def emit_projection_proof(output, module, exterior, width_index, widths):
    plain = f"Order67FourFiveEighteenRup{exterior}Plain"
    plain_check = f"  rw [{plain}.plain_correct]"
    if width_index != 0:
        plain_check += "\n  decide +kernel"
    source = f'''import {module}Steps
import {plain}

/-! Connect the checked raw formula to the graph projection. -/
namespace Erdos151.Order67.{module}

private def widths : List Nat := {widths}

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option pp.maxSteps 1000

private theorem plain_part : (eighteenCutPlainParts {plain}.far).flatten =
    formula.clauses.toList.take {plain}.plainSize := by
{plain_check}

private theorem counter_part : eighteenCutCounterClauses {plain}.far widths =
    formula.clauses.toList.drop {plain}.plainSize := by
  decide +kernel

theorem projection_unsat : (eighteenCutFormula {plain}.far widths).Unsat := by
  rw [eighteen_cut_formula_eq_of_parts plain_part counter_part]
  exact unsat

end Erdos151.Order67.{module}
'''
    write_source(output / f"{module}Projection.lean", source)


def emit_assembly(output):
    imports = "\n".join(f"import Order67FourFiveEighteenRup{i}_{j}Projection" for i in range(8) for j in range(3))
    clauses = []
    for i in range(8):
        clauses.append("  · rcases hWidths with rfl | rfl | rfl")
        clauses.extend(f"    · exact Order67FourFiveEighteenRup{i}_{j}.projection_unsat" for j in range(3))
    source = f'''import Order67FourFiveEighteenCertifiedDensity
{imports}

/-! The kernel-checked 49-edge floor on eighteen vertices. -/
namespace Erdos151.Order67

open SimpleGraph

theorem eighteen_cut_family_unsat :
    ∀ far ∈ residualTwelveExactAtlasRows, ∀ widths ∈ eighteenCutWidths, (eighteenCutFormula far widths).Unsat := by
  intro far hFar widths hWidths
  simp only [residualTwelveExactAtlasRows, eighteenCutWidths, List.mem_cons, List.not_mem_nil, or_false] at hFar hWidths
  rcases hFar with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
{chr(10).join(clauses)}

theorem residual_eighteen_edges_ge_49 {{G : SimpleGraph (Fin 18)}} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 49 ≤ G.edgeFinset.card :=
  residual_eighteen_edges_ge_49_of_unsat_cuts hG hGc eighteen_cut_family_unsat

end Erdos151.Order67
'''
    write_source(output / "Order67FourFiveEighteenRupVerifiedDensity.lean", source)


def generate(archive, output, block_size):
    output.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((archive / "manifest.json").read_bytes())
    repo = Path(__file__).resolve().parent
    atlas = (repo / "Order67ResidualTwelveExactAtlasData.lean").read_text(encoding="utf-8")
    exteriors = [json.loads(row) for row in re.findall(r"#(\[[\d, ]+\])", atlas)]
    if len(exteriors) != 8 or any(len(rows) != 12 for rows in exteriors):
        raise ValueError("Expected eight exterior row arrays of size twelve")
    profiles = [[4, 2, 2, 2, 2], [3, 3, 2, 2, 2], [3, 2, 3, 2, 2]]
    for case in manifest["cases"]:
        i, j = case["exterior_index"], case["width_index"]
        module = f"Order67FourFiveEighteenRup{i}_{j}"
        cnf = checked_text(archive / case["formula"], case["formula_sha256"])
        lrat = checked_text(archive / case["proof"], case["proof_sha256"])
        formula = read_formula(cnf, case["variables"], case["clauses"])
        steps = read_rup_trace(lrat, len(formula), case["variables"])
        emit_case(output, module, formula, steps, block_size)
        if j == 0:
            split = next(k for k, clause in enumerate(formula) if any(abs(lit) > 60 for lit in clause))
            emit_plain_proof(output, i, exteriors[i], split)
        emit_projection_proof(output, module, i, j, profiles[j])
    emit_assembly(output)
    print(f"Emitted kernel replay modules for {len(manifest['cases'])} cases.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--block-size", type=int, default=64)
    args = parser.parse_args()
    if args.block_size < 1:
        parser.error("Block size must be positive")
    generate(args.archive, args.output, args.block_size)
