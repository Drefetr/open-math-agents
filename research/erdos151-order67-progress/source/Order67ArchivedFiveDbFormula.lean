import Order67ArchivedFiveDbSegment15
import Std.Tactic.BVDecide.LRAT.Parser

namespace Erdos151.Order67.ArchivedFiveDbFormula

open Std.Sat Std.Tactic.BVDecide.LRAT Erdos151.Order67.ArchivedFiveSegmentReplay

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem final_rup_checked : rup snapshot15 [] #[792, 796, 766, 613] = true := by
  decide +kernel

theorem formula_unsat : formula.Unsat := by
  intro a
  cases hv : formula.eval a with
  | false => rfl
  | true =>
    have h00 : dbSat a snapshot00 := restrictIds_sat a (initialDB formula) retainedOriginalIds (initial_sat formula a hv)
    have h01 := replayPrefix_sound a traceChunk01 snapshot00 snapshot01 h00 segment01_checked
    have h02 := replayPrefix_sound a traceChunk02 snapshot01 snapshot02 h01 segment02_checked
    have h03 := replayPrefix_sound a traceChunk03 snapshot02 snapshot03 h02 segment03_checked
    have h04 := replayPrefix_sound a traceChunk04 snapshot03 snapshot04 h03 segment04_checked
    have h05 := replayPrefix_sound a traceChunk05 snapshot04 snapshot05 h04 segment05_checked
    have h06 := replayPrefix_sound a traceChunk06 snapshot05 snapshot06 h05 segment06_checked
    have h07 := replayPrefix_sound a traceChunk07 snapshot06 snapshot07 h06 segment07_checked
    have h08 := replayPrefix_sound a traceChunk08 snapshot07 snapshot08 h07 segment08_checked
    have h09 := replayPrefix_sound a traceChunk09 snapshot08 snapshot09 h08 segment09_checked
    have h10 := replayPrefix_sound a traceChunk10 snapshot09 snapshot10 h09 segment10_checked
    have h11 := replayPrefix_sound a traceChunk11 snapshot10 snapshot11 h10 segment11_checked
    have h12 := replayPrefix_sound a traceChunk12 snapshot11 snapshot12 h11 segment12_checked
    have h13 := replayPrefix_sound a traceChunk13 snapshot12 snapshot13 h12 segment13_checked
    have h14 := replayPrefix_sound a traceChunk14 snapshot13 snapshot14 h13 segment14_checked
    have h15 := replayPrefix_sound a traceChunk15 snapshot14 snapshot15 h14 segment15_checked
    exact False.elim (final_false a snapshot15 final_rup_checked h15)

private def blueprintBytes : String := "{\"base\":258,\"plain\":[[71,77],[37,38],[36,42],[24,25],[10,12],[14,16,18,20],[-210,8],[210,211,212],[-213,12],[-214,16,20],[-215,26,32,54,58,102],[213,214,215]],\"requests\":[{\"input\":[8,12,14,25,38,53,73,74,75,76,98,99,100,101],\"bound\":2,\"guard\":210},{\"input\":[8,12,14,25,38,53,73,74,75,76,98,99,100,101],\"bound\":2,\"guard\":211},{\"input\":[20,32,33,43,48,58,63,68,76,83,88,93,101,108,113,118,123,9,10,24,37,52,72,97],\"bound\":1,\"guard\":211},{\"input\":[8,12,14,25,38,53,73,74,75,76,98,99,100,101],\"bound\":2,\"guard\":212},{\"input\":[20,32,33,43,48,58,63,68,76,83,88,93,101,108,113,118,123,9,10,24,37,52,72,97],\"bound\":1,\"guard\":212},{\"input\":[12,16,18,19,20,26,28,31,32,42,54,55,57,58,77,102],\"bound\":2,\"guard\":213},{\"input\":[20,32,33,43,48,58,63,68,76,83,88,93,101,108,113,118,123,6,10,23,36,51,71,96],\"bound\":1,\"guard\":213},{\"input\":[12,16,18,19,20,26,28,31,32,42,54,55,57,58,77,102],\"bound\":2,\"guard\":214},{\"input\":[20,32,33,43,48,58,63,68,76,83,88,93,101,108,113,118,123,6,10,23,36,51,71,96],\"bound\":1,\"guard\":214},{\"input\":[12,16,18,19,20,26,28,31,32,42,54,55,57,58,77,102],\"bound\":2,\"guard\":215},{\"input\":[20,32,33,43,48,58,63,68,76,83,88,93,101,108,113,118,123,6,10,23,36,51,71,96],\"bound\":1,\"guard\":215}]}\n"

private def lratBytes : ByteArray := ByteArray.mk #[97, 182, 11, 175, 3, 221, 7, 157, 8, 0, 244, 9, 164, 11, 6, 0, 97, 184, 11, 73, 209, 6, 183, 7, 174, 3, 0, 148, 9, 132, 7, 24, 0, 97, 186, 11, 85, 213, 6, 247, 6, 174, 3, 0, 228, 7, 24, 18, 144, 7, 134, 5, 2, 136, 5, 134, 6, 146, 5, 250, 5, 156, 5, 240, 5, 166, 5, 230, 5, 176, 5, 220, 5, 186, 5, 218, 5, 196, 5, 206, 5, 0, 97, 188, 11, 165, 3, 29, 25, 0, 14, 26, 34, 30, 0, 97, 190, 11, 189, 4, 167, 3, 0, 158, 1, 160, 1, 170, 1, 8, 4, 244, 2, 248, 2, 0, 100, 158, 1, 0, 97, 192, 11, 185, 4, 167, 3, 29, 0, 156, 1, 190, 11, 0, 100, 156, 1, 0, 97, 194, 11, 167, 3, 29, 25, 0, 152, 1, 192, 11, 0, 97, 196, 11, 155, 5, 169, 3, 0, 154, 3, 156, 3, 166, 3, 8, 4, 240, 4, 244, 4, 0, 100, 154, 3, 0, 97, 198, 11, 151, 5, 169, 3, 29, 0, 152, 3, 196, 11, 0, 100, 152, 3, 0, 97, 200, 11, 29, 25, 0, 188, 11, 194, 11, 16, 148, 3, 198, 11, 0, 100, 188, 11, 0, 97, 202, 11, 213, 6, 247, 6, 183, 7, 174, 3, 0, 186, 11, 6, 148, 9, 24, 18, 144, 7, 134, 5, 2, 136, 5, 134, 6, 146, 5, 250, 5, 156, 5, 240, 5, 230, 5, 220, 5, 210, 5, 200, 5, 190, 5, 180, 5, 170, 5, 160, 5, 168, 5, 150, 5, 140, 5, 148, 5, 138, 5, 12, 200, 11, 0, 97, 204, 11, 24, 179, 7, 174, 3, 0, 10, 18, 136, 9, 24, 0, 97, 206, 11, 173, 3, 247, 6, 183, 7, 0, 228, 7, 148, 9, 6, 0, 97, 208, 11, 247, 6, 25, 183, 7, 174, 3, 0, 200, 11, 202, 11, 206, 11, 24, 136, 7, 134, 5, 134, 7, 136, 5, 6, 146, 5, 212, 5, 156, 5, 200, 5, 190, 5, 180, 5, 170, 5, 160, 5, 168, 5, 150, 5, 140, 5, 148, 5, 138, 5, 12, 0, 97, 210, 11, 128, 6, 243, 5, 171, 3, 28, 0, 136, 5, 146, 5, 156, 5, 160, 5, 168, 5, 150, 5, 140, 5, 148, 5, 138, 5, 12, 0, 97, 212, 11, 145, 6, 171, 3, 0, 210, 5, 212, 5, 220, 5, 6, 230, 5, 134, 7, 240, 5, 136, 7, 250, 5, 144, 7, 134, 6, 2, 0, 100, 210, 5, 0, 97, 214, 11, 141, 6, 171, 3, 0, 200, 5, 212, 11, 0, 100, 200, 5, 0, 97, 216, 11, 137, 6, 171, 3, 0, 190, 5, 214, 11, 0, 100, 190, 5, 0, 97, 218, 11, 133, 6, 171, 3, 0, 180, 5, 216, 11, 0, 100, 180, 5, 0, 97, 220, 11, 129, 6, 171, 3, 0, 170, 5, 218, 11, 0, 100, 170, 5, 0, 97, 222, 11, 243, 5, 171, 3, 28, 0, 210, 11, 220, 11, 0, 100, 210, 11, 0, 97, 224, 11, 171, 3, 25, 0, 200, 11, 134, 5, 222, 11, 0, 97, 226, 11, 25, 183, 7, 174, 3, 0, 208, 11, 224, 11, 24, 150, 7, 216, 7, 152, 7, 206, 7, 162, 7, 196, 7, 172, 7, 186, 7, 184, 7, 176, 7, 20, 166, 7, 154, 7, 156, 7, 0, 100, 208, 11, 0, 97, 228, 11, 232, 6, 173, 3, 0, 182, 7, 190, 7, 172, 7, 20, 162, 7, 160, 7, 0, 100, 182, 7, 0, 97, 230, 11, 236, 6, 173, 3, 0, 192, 7, 228, 11, 0, 100, 192, 7, 0, 97, 232, 11, 240, 6, 173, 3, 0, 202, 7, 230, 11, 0, 100, 202, 7, 0, 97, 234, 11, 244, 6, 173, 3, 0, 212, 7, 232, 11, 0, 100, 212, 7, 0, 97, 236, 11, 248, 6, 173, 3, 0, 222, 7, 234, 11, 0, 100, 222, 7, 0, 97, 238, 11, 250, 6, 173, 3, 85, 0, 234, 7, 236, 11, 0, 100, 234, 7, 0, 97, 240, 11, 183, 7, 187, 7, 174, 3, 0, 226, 11, 18, 24, 148, 9, 160, 9, 6, 2, 150, 8, 138, 8, 128, 8, 246, 7, 236, 7, 238, 11, 0, 97, 242, 11, 173, 3, 182, 7, 187, 7, 0, 140, 9, 160, 9, 138, 9, 2, 10, 150, 8, 150, 7, 138, 8, 152, 7, 128, 8, 162, 7, 246, 7, 172, 7, 236, 7, 226, 7, 216, 7, 206, 7, 196, 7, 186, 7, 176, 7, 184, 7, 166, 7, 20, 156, 7, 154, 7, 0, 97, 244, 11, 171, 3, 0, 18, 224, 11, 0, 97, 246, 11, 73, 173, 3, 0, 148, 9, 150, 9, 242, 11, 152, 9, 0, 100, 148, 9, 0, 97, 248, 11, 85, 173, 3, 0, 228, 7, 238, 11, 216, 7, 236, 7, 206, 7, 246, 7, 196, 7, 128, 8, 186, 7, 138, 8, 176, 7, 150, 8, 166, 7, 2, 156, 7, 160, 9, 152, 9, 146, 9, 140, 9, 138, 9, 10, 150, 7, 152, 7, 154, 7, 162, 7, 20, 172, 7, 184, 7, 0, 100, 228, 7, 0, 97, 250, 11, 173, 3, 0, 246, 11, 6, 248, 11, 0, 97, 252, 11, 174, 3, 0, 250, 11, 244, 11, 24, 0, 97, 254, 11, 25, 204, 7, 0, 252, 11, 192, 9, 182, 9, 172, 9, 166, 9, 200, 11, 168, 9, 178, 9, 188, 9, 200, 9, 180, 9, 170, 9, 12, 0, 97, 128, 12, 85, 155, 1, 0, 252, 11, 166, 10, 154, 10, 144, 10, 134, 10, 252, 9, 128, 10, 130, 10, 140, 10, 150, 10, 132, 10, 250, 9, 160, 10, 238, 9, 170, 10, 246, 9, 162, 10, 228, 9, 172, 10, 218, 9, 22, 216, 9, 0, 97, 130, 12, 155, 1, 0, 252, 11, 166, 10, 154, 10, 144, 10, 134, 10, 252, 9, 128, 12, 242, 9, 6, 232, 9, 164, 11, 222, 9, 156, 11, 212, 9, 154, 11, 202, 9, 10, 254, 11, 0, 97, 132, 12, 142, 1, 0, 130, 12, 2, 0, 97, 134, 12, 161, 8, 0, 132, 12, 252, 11, 176, 11, 0, 97, 136, 12, 159, 8, 0, 134, 12, 252, 11, 168, 11, 0, 97, 138, 12, 103, 0, 134, 12, 252, 11, 172, 11, 0, 97, 140, 12, 73, 0, 136, 12, 252, 11, 166, 11, 0, 97, 142, 12, 157, 8, 0, 136, 12, 252, 11, 162, 11, 0, 97, 144, 12, 84, 0, 140, 12, 6, 0, 97, 146, 12, 155, 8, 0, 142, 12, 252, 11, 156, 11, 0, 97, 148, 12, 47, 0, 142, 12, 252, 11, 160, 11, 0, 97, 150, 12, 226, 7, 0, 144, 12, 252, 11, 128, 10, 0, 97, 152, 12, 221, 7, 0, 144, 12, 252, 11, 244, 9, 0, 97, 154, 12, 21, 0, 146, 12, 252, 11, 154, 11, 0, 97, 156, 12, 153, 8, 0, 146, 12, 252, 11, 150, 11, 0, 97, 158, 12, 230, 7, 0, 150, 12, 252, 11, 130, 10, 0, 97, 160, 12, 217, 7, 0, 152, 12, 252, 11, 232, 9, 0, 97, 162, 12, 24, 0, 154, 12, 10, 0, 97, 164, 12, 151, 8, 0, 156, 12, 252, 11, 144, 11, 0, 97, 166, 12, 13, 0, 156, 12, 252, 11, 148, 11, 0, 97, 168, 12, 234, 7, 0, 158, 12, 252, 11, 140, 10, 0, 97, 170, 12, 213, 7, 0, 160, 12, 252, 11, 222, 9, 0, 97, 172, 12, 190, 7, 0, 162, 12, 252, 11, 166, 9, 0, 97, 174, 12, 29, 0, 162, 12, 200, 11, 0, 97, 176, 12, 204, 7, 0, 162, 12, 254, 11, 0, 97, 178, 12, 149, 8, 0, 164, 12, 252, 11, 138, 11, 0, 97, 180, 12, 247, 1, 0, 164, 12, 252, 11, 142, 11, 0, 97, 182, 12, 238, 7, 0, 168, 12, 252, 11, 150, 10, 0, 97, 184, 12, 209, 7, 0, 170, 12, 252, 11, 212, 9, 0, 97, 186, 12, 192, 7, 0, 172, 12, 252, 11, 168, 9, 0, 97, 188, 12, 0, 176, 12, 184, 12, 252, 11, 202, 9, 0]

private def dimacsLiteral (l : Literal Nat) : String :=
  (if l.2 then "" else "-") ++ toString l.1

private def dimacsBytes (f : CNF Nat) : String :=
  "p cnf 529 730\n" ++ String.intercalate "\n"
    (f.clauses.toList.map fun c => String.intercalate " " (c.map dimacsLiteral) ++ " 0") ++ "\n"

end Erdos151.Order67.ArchivedFiveDbFormula

namespace Erdos151.Order67.ArchivedFiveDbFormula

open Std.Tactic.BVDecide.LRAT

def verifyArchive (args : List String) : IO Unit := do
  let [blueprint, cnf, lrat] := args
    | throw (IO.userError "Expected blueprint JSON, DIMACS, and binary LRAT paths")
  unless (← IO.FS.readFile blueprint) == blueprintBytes do
    throw (IO.userError "blueprint bytes differ")
  unless (← IO.FS.readFile cnf) == dimacsBytes formula do
    throw (IO.userError "cnf bytes differ")
  unless (← IO.FS.readFile cnf) == dimacsBytes generatedFormula do
    throw (IO.userError "generated encoding differs")
  unless (← IO.FS.readBinFile lrat) == lratBytes do
    throw (IO.userError "lrat bytes differ")
  let parsed ← loadLRATProof lrat
  unless lratProofToString parsed == lratProofToString trace do
    throw (IO.userError "Binary LRAT actions differ from the kernel-reflected trace")
  IO.println "Archived blueprint, DIMACS, and LRAT bytes matched the kernel-reflected case"

end Erdos151.Order67.ArchivedFiveDbFormula
