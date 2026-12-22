import Order67RootCoverageGroup249
import Std.Tactic.BVDecide.LRAT
import Std.Tactic.BVDecide.LRAT.Parser

/-! Export and check the exact Lean-compiled rooted coverage CNF for topology 249. -/

open Erdos151.Order67.RootCoverageGroup249
open Erdos151.Order67.RootCoverageCircuit (Rows Vertex)
open Std.Sat Std.Tactic.BVDecide.LRAT

theorem group249_represented_of_checked {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses rows selected rank) (proof : Array IntAction) (hp : check proof formula249) :
    ∃ r, Nonempty (graph (representativeRows r) ≃g graph rows) :=
  represented_of_formula249_unsat h (check_sound proof formula249 hp)

#print axioms catalogue_approved
#print axioms group249_represented_of_checked

private def dimacsLiteral (l : Literal Nat) : String :=
  (if l.2 then "" else "-") ++ toString (l.1 + 1)

def main (args : List String) : IO Unit := do
  match args with
  | ["export", filename] =>
    let clauses := formula249.clauses
    let vars := clauses.foldl (fun bound row => row.foldl (fun m l => max m (l.1 + 1)) bound) 0
    let body := clauses.toList.map fun row => String.intercalate " " ((row.map dimacsLiteral) ++ ["0"])
    IO.FS.writeFile filename (String.intercalate "\n" (s!"p cnf {vars} {clauses.size}" :: body) ++ "\n")
    IO.println s!"Exported {clauses.size} Lean clauses over {vars} DIMACS IDs"
  | ["check", filename] =>
    let proof ← loadLRATProof filename
    unless check proof formula249 do
      throw (IO.userError "Lean's verified LRAT checker rejected the topology-249 trace")
    IO.println "Lean's verified LRAT checker accepted the trace against formula249"
  | _ => throw (IO.userError "Expected export <CNF path> or check <LRAT path>")
