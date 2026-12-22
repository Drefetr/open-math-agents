import Std.Sat.CNF
import Std.Tactic.BVDecide.LRAT
import Std.Tactic.BVDecide.LRAT.Parser

/-! Check the DIMACS and LRAT files exported by the marked incidence replays. -/

open Std.Sat Std.Tactic.BVDecide.LRAT

private def tokens (line : String) : List String :=
  (line.trimAscii.toString.splitOn " ").filter fun part => !part.isEmpty

private def parseClause (line : String) : Except String (CNF.Clause Nat) := do
  let literals : List Int ← (tokens line).mapM fun token =>
    match token.toInt? with
    | some literal => pure literal
    | none => throw "Invalid literal"
  match literals.reverse with
  | 0 :: reversed =>
    if reversed.contains 0 then
      throw "Unexpected zero within DIMACS clause"
    else
      return reversed.reverse.map fun lit => (lit.natAbs - 1, lit > 0)
  | _ => throw "Missing DIMACS clause terminator"

private def loadCNF (path : System.FilePath) : IO (CNF Nat) := do
  let lines ← IO.FS.lines path
  let some header := lines[0]? | throw (IO.userError "Missing DIMACS header")
  let ["p", "cnf", vars, count] := tokens header
    | throw (IO.userError "Invalid DIMACS header")
  let some vars := vars.toNat? | throw (IO.userError "Invalid DIMACS variable count")
  let some count := count.toNat? | throw (IO.userError "Invalid DIMACS clause count")
  let mut clauses := #[]
  for line in lines[1...*] do
    if !line.trimAscii.isEmpty then
      match parseClause line with
      | .error msg => throw (IO.userError msg)
      | .ok clause =>
        if !clause.all (fun lit => lit.1 < vars) then
          throw (IO.userError "DIMACS variable out of range")
        clauses := clauses.push clause
  if clauses.size != count then
    throw (IO.userError "DIMACS clause count mismatch")
  return ⟨clauses⟩

private def fourMarkProfiles : List (String × Nat) :=
  [("empty", 16), ("edge", 4), ("matching", 1), ("fork", 2), ("path", 1), ("cycle", 1)]

private def fiveMarkProfiles : List (String × Nat) :=
  ["empty", "edge", "matching", "two-edge-path", "path-and-edge", "three-edge-path",
    "four-edge-path", "four-cycle", "five-cycle"].map fun name => (name, 1)

private def sixMarkProfiles : List (String × Nat) := [("geometry", 14)]

private def sevenMarkProfiles : List (String × Nat) := [("geometry", 22), ("six-peer", 1)]

private def eightMarkProfiles : List (String × Nat) := [("geometry", 35), ("width-seven", 1)]

private def nineMarkProfiles : List (String × Nat) := [("geometry", 51)]

private def tenMarkProfiles : List (String × Nat) := [("eleven", 77), ("mixed", 77)]

private def elevenMarkProfiles : List (String × Nat) := [("eleven", 110), ("mixed", 110)]

private def twelveMarkProfiles : List (String × Nat) := [("eleven", 162), ("mixed", 162)]

private def thirteenMarkProfiles : List (String × Nat) := [("eleven", 33), ("mixed", 33)]

private def fourteenMarkProfiles : List (String × Nat) := [("eleven", 7), ("mixed", 7)]

private def sevenSpokeLeafProfiles : List (String × Nat) := [("seven-spoke-leaves", 1)]

private def sixSpokeLeafProfiles : List (String × Nat) := [("six-spoke-leaves", 47)]

private def fiveSpokeLeafProfiles : List (String × Nat) := [("five-spoke-leaves", 28)]

private def fourSpokeLeafProfiles : List (String × Nat) := [("four-spoke-leaves", 3)]

private def widthSevenPTZProfiles : List (String × Nat) := [("width-seven-ptz", 1)]

private def sixSpokeTProfiles : List (String × Nat) := [("six-spoke-t", 16)]

private def fiveSpokeTProfiles : List (String × Nat) := [("five-spoke-t", 12)]

private def fourSpokeTProfiles : List (String × Nat) := [("four-spoke-t", 49)]

private def sixMarksTwoIsolatesAllTProfiles : List (String × Nat) :=
  [("six-marks-two-isolates-all-t", 1)]

private def sixMarksTwoIsolatesNoTProfiles : List (String × Nat) :=
  [("six-marks-two-isolates-no-t", 3)]

private def sixMarksOneIsolateNoTProfiles : List (String × Nat) :=
  [("six-marks-one-isolate-no-t", 2)]

private def sixMarksOneIsolateSevenTProfiles : List (String × Nat) :=
  [("six-marks-one-isolate-seven-t", 3)]

private def sixMarksOneIsolateFiveSixTProfiles : List (String × Nat) :=
  [("six-marks-one-isolate-five-six-t", 5)]

def main (args : List String) : IO Unit := do
  let (folder, profiles) ← match args with
    | [folder] => pure (folder, fourMarkProfiles)
    | ["--five", folder] => pure (folder, fiveMarkProfiles)
    | ["--six", folder] => pure (folder, sixMarkProfiles)
    | ["--seven", folder] => pure (folder, sevenMarkProfiles)
    | ["--eight", folder] => pure (folder, eightMarkProfiles)
    | ["--nine", folder] => pure (folder, nineMarkProfiles)
    | ["--ten", folder] => pure (folder, tenMarkProfiles)
    | ["--eleven", folder] => pure (folder, elevenMarkProfiles)
    | ["--twelve", folder] => pure (folder, twelveMarkProfiles)
    | ["--thirteen", folder] => pure (folder, thirteenMarkProfiles)
    | ["--fourteen", folder] => pure (folder, fourteenMarkProfiles)
    | ["--seven-spoke-leaves", folder] => pure (folder, sevenSpokeLeafProfiles)
    | ["--six-spoke-leaves", folder] => pure (folder, sixSpokeLeafProfiles)
    | ["--five-spoke-leaves", folder] => pure (folder, fiveSpokeLeafProfiles)
    | ["--four-spoke-leaves", folder] => pure (folder, fourSpokeLeafProfiles)
    | ["--width-seven-ptz", folder] => pure (folder, widthSevenPTZProfiles)
    | ["--six-spoke-t", folder] => pure (folder, sixSpokeTProfiles)
    | ["--five-spoke-t", folder] => pure (folder, fiveSpokeTProfiles)
    | ["--four-spoke-t", folder] => pure (folder, fourSpokeTProfiles)
    | ["--six-marks-two-isolates-all-t", folder] => pure (folder, sixMarksTwoIsolatesAllTProfiles)
    | ["--six-marks-two-isolates-no-t", folder] => pure (folder, sixMarksTwoIsolatesNoTProfiles)
    | ["--six-marks-one-isolate-no-t", folder] => pure (folder, sixMarksOneIsolateNoTProfiles)
    | ["--six-marks-one-isolate-seven-t", folder] => pure (folder, sixMarksOneIsolateSevenTProfiles)
    | ["--six-marks-one-isolate-five-six-t", folder] => pure (folder, sixMarksOneIsolateFiveSixTProfiles)
    | _ => throw (IO.userError "Expected an optional mark-count flag and a certificate directory")
  let dir := System.FilePath.mk folder
  let mut checked := 0
  for (name, count) in profiles do
    for index in [:count] do
      let suffix := if index < 10 then s!"0{index}" else toString index
      let stem := s!"{name}-{suffix}"
      let formula ← loadCNF (dir / (stem ++ ".cnf"))
      let proof ← loadLRATProof (dir / (stem ++ ".lrat"))
      if !check proof formula then
        throw (IO.userError s!"LRAT check failed for {stem}")
      checked := checked + 1
  IO.println s!"Lean LRAT checker accepted {checked} certificates"
