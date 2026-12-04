import Std.Sat.CNF
import Std.Tactic.BVDecide.LRAT
import Std.Tactic.BVDecide.LRAT.Parser

/-! Check the exact rooted coverage pilot DIMACS and binary LRAT. -/

open Std.Sat Std.Tactic.BVDecide.LRAT

private def tokens (line : String) : List String :=
  (line.trimAscii.toString.splitOn " ").filter fun part => !part.isEmpty

private def readFormula (path : System.FilePath) : IO (CNF Nat) := do
  let lines ← IO.FS.lines path
  let some header := lines[0]? | throw (IO.userError "Missing DIMACS header")
  let ["p", "cnf", vars, count] := tokens header
    | throw (IO.userError "Invalid DIMACS header")
  let some vars := vars.toNat? | throw (IO.userError "Invalid variable count")
  let some count := count.toNat? | throw (IO.userError "Invalid clause count")
  let mut clauses : Array (CNF.Clause Nat) := #[]
  for line in lines[1...*] do
    if !line.trimAscii.isEmpty then
      let some signed := (tokens line).mapM String.toInt?
        | throw (IO.userError "Invalid numeric literal")
      match signed.reverse with
      | 0 :: reversed =>
        if reversed.any (fun lit => lit = 0 || lit.natAbs > vars) then
          throw (IO.userError "Unexpected zero or out-of-range literal")
        clauses := clauses.push (reversed.reverse.map fun lit => (lit.natAbs - 1, decide (lit > 0)))
      | _ => throw (IO.userError "Missing clause terminator")
  if clauses.size != count then
    throw (IO.userError "Clause count mismatch")
  return ⟨clauses⟩

def main (args : List String) : IO Unit := do
  let [dimacs, lrat] := args | throw (IO.userError "Expected the DIMACS and LRAT paths")
  let formula ← readFormula dimacs
  let proof ← loadLRATProof lrat
  unless check proof formula do
    throw (IO.userError "Lean LRAT checker rejected the coverage trace")
  IO.println "Lean LRAT checker accepted the group 250 coverage trace"
