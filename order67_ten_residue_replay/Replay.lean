import Order67TenResidueFormula
import Order67TenResidueBaseCore
import Std.Tactic.BVDecide.LRAT
import Std.Tactic.BVDecide.LRAT.Parser

/-! Export and check the exact Lean formulas for the tight twelve-vertex residue. -/
open Erdos151.Order67 Erdos151.Order67.TenResidueFormula
open Std.Sat Std.Tactic.BVDecide.LRAT

private def dimacsLiteral (l : Literal Nat) : String :=
  (if l.2 then "" else "-") ++ toString (l.1 + 1)

private def exportFormula (path : System.FilePath) (formula : CNF Nat) : IO Unit := do
  let clauses := formula.clauses
  let vars := clauses.foldl (fun bound row => row.foldl (fun m l => max m (l.1 + 1)) bound) 0
  let body := clauses.toList.map fun row => String.intercalate " " ((row.map dimacsLiteral) ++ ["0"])
  IO.FS.writeFile path (String.intercalate "\n" (s!"p cnf {vars} {clauses.size}" :: body) ++ "\n")

def main (args : List String) : IO Unit := do
  let [command, dir] := args
    | throw (IO.userError "Expected export DIRECTORY or check DIRECTORY")
  let dir : System.FilePath := dir
  for (label, paths, codes) in [("matching", false, residueMatchingBaseCodes),
      ("paths", true, residuePathsBaseCodes)] do
    for code in codes do
      let stem := s!"{label}-{code}"
      let formula := fixedBaseFormula paths (residueBaseAdj code)
      match command with
      | "export" => exportFormula (dir / (stem ++ ".cnf")) formula
      | "check" =>
        let proof ← loadLRATProof (dir / (stem ++ ".lrat"))
        unless check proof formula do
          throw (IO.userError s!"Lean's verified LRAT checker rejected {stem}")
        IO.println s!"Accepted {stem}"
      | _ => throw (IO.userError "Expected export DIRECTORY or check DIRECTORY")

#print axioms fixedBaseFormula_sat
