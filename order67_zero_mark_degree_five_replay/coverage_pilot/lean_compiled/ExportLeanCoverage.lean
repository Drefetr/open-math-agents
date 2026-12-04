import Order67RootCoverageGroup250
import Std.Tactic.BVDecide.LRAT
import Std.Tactic.BVDecide.LRAT.Parser

/-! Writes and checks the CNF defined by Lean, preserving its variable IDs. -/

open Erdos151.Order67.RootCoverageGroup250
open Std.Sat Std.Tactic.BVDecide.LRAT

theorem group250_represented_of_checked {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses rows selected rank) (proof : Array IntAction) (hp : check proof formula250) :
    ∃ r, Nonempty (graph (representativeRows r) ≃g graph rows) :=
  represented_of_formula250_unsat h (check_sound proof formula250 hp)

#print axioms blockers_approved
#print axioms formula250_sat_of_not_represented
#print axioms group250_represented_of_checked

private def dimacsLiteral (l : Literal Nat) : String :=
  (if l.2 then "" else "-") ++ toString (l.1 + 1)

def main (args : List String) : IO Unit := do
  match args with
  | ["export", filename] =>
    let clauses := formula250.clauses
    let vars := clauses.foldl (fun bound clause => clause.foldl (fun m l => max m (l.1 + 1)) bound) 0
    let body := clauses.toList.map fun c => String.intercalate " " ((c.map dimacsLiteral) ++ ["0"])
    IO.FS.writeFile filename (String.intercalate "\n" (s!"p cnf {vars} {clauses.size}" :: body) ++ "\n")
    IO.println s!"Exported {clauses.size} Lean clauses over {vars} DIMACS IDs"
  | ["check", filename] =>
    let proof ← loadLRATProof filename
    unless check proof formula250 do
      throw (IO.userError "Lean's verified LRAT checker rejected the topology-250 trace")
    IO.println "Lean's verified LRAT checker accepted the trace against formula250"
  | _ => throw (IO.userError "Expected export <CNF path> or check <LRAT path>")
