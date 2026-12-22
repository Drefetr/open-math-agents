import Lean
import Order67SequentialLRAT
import Std.Tactic.BVDecide.LRAT.Parser

/-! Compare an incidence blueprint with the DIMACS emitted for its LRAT proof. -/

open Lean Std.Sat Std.Tactic.BVDecide.LRAT Erdos151.Order67

private structure WireRequest where
  input : List Int
  bound : Nat
  guard : Option Int
  deriving FromJson

private structure WireBlueprint where
  base : Nat
  plain : Array (List Int)
  requests : List WireRequest
  deriving FromJson

private def wireLiteral (l : Int) : Literal Nat :=
  (l.natAbs, decide (0 < l))

private def WireRequest.decode (r : WireRequest) : SequentialRequest :=
  ⟨r.input.map wireLiteral, r.bound, r.guard.map wireLiteral⟩

private def WireBlueprint.primary (b : WireBlueprint) : Bool :=
  let valid (l : Int) := 0 < l.natAbs && l.natAbs ≤ b.base
  b.plain.all (fun c => c.all valid) &&
    b.requests.all (fun r => r.input.all valid && (r.guard.map valid).getD true)

private def dimacsLiteral (l : Literal Nat) : String :=
  (if l.2 then "" else "-") ++ toString l.1

private def compareDimacs (f : CNF Nat) (path : System.FilePath) : IO Unit := do
  let top := f.clauses.foldl (fun m c => c.foldl (fun m l => max m l.1) m) 0
  let file ← IO.FS.Handle.mk path .read
  let header ← file.getLine
  let expected := s!"p cnf {top} {f.clauses.size}"
  unless header.trimAscii.toString == expected do
    throw (IO.userError s!"DIMACS header differs from {expected}")
  for i in [:f.clauses.size] do
    let line ← file.getLine
    let clause := String.intercalate " " (f.clauses[i]!.map dimacsLiteral) ++ " 0"
    unless line.trimAscii == clause.trimAscii do
      throw (IO.userError s!"DIMACS clause {i + 1} differs from the numbered Lean encoder")
  unless (← file.getLine).isEmpty do
    throw (IO.userError "DIMACS contains extra lines")
  IO.println s!"Lean matched all {f.clauses.size} DIMACS clauses"

def main (args : List String) : IO Unit := do
  let (blueprint, dimacs, trace) ← match args with
    | [b, d] => pure (b, d, none)
    | [b, d, t] => pure (b, d, some t)
    | _ => throw (IO.userError "Expected blueprint JSON, DIMACS, and optional LRAT")
  let input ← IO.FS.readFile blueprint
  let .ok json := Json.parse input
    | throw (IO.userError "Invalid incidence blueprint JSON")
  let .ok b := fromJson? (α := WireBlueprint) json
    | throw (IO.userError "Invalid incidence blueprint fields")
  unless b.primary do
    throw (IO.userError "The blueprint uses an invalid primary variable")
  let plain : CNF Nat := ⟨b.plain.map (List.map wireLiteral)⟩
  let formula := plainAndSequential plain (b.requests.map WireRequest.decode) b.base
  compareDimacs formula dimacs
  if let some path := trace then
    let proof ← loadLRATProof path
    unless check proof (zeroIndexed formula) do
      throw (IO.userError "LRAT rejected the encoded blueprint")
    IO.println "Lean accepted the LRAT proof of the encoded blueprint"
