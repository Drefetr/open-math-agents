import Order67FourFiveEighteenCNF
import Order67ResidualTwelveExactAtlasData
import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Parser

/-! Compare the exported formulas and replay every LRAT trace through Lean's checker. -/

open Erdos151.Order67 Std.Sat Std.Tactic.BVDecide.LRAT

def main (args : List String) : IO Unit := do
  let [directory] := args
    | throw (IO.userError "Expected a certificate directory")
  let path := System.FilePath.mk directory
  let mut checked := 0
  let mut actions := 0
  for (far, i) in residualTwelveExactAtlasRows.zipIdx do
    for (widths, j) in eighteenCutWidths.zipIdx do
      let formula := eighteenCutFormula far widths
      let stem := s!"exterior-{i}-width-{j}"
      unless (← IO.FS.readFile (path / (stem ++ ".cnf"))) == formula.dimacs do
        throw (IO.userError s!"Formula mismatch for {stem}")
      let trace ← loadLRATProof (path / (stem ++ ".lrat"))
      unless check trace formula do
        throw (IO.userError s!"Trace check failed for {stem}")
      checked := checked + 1
      actions := actions + trace.size
  IO.println s!"Checked {checked} exact formulas and LRAT traces with {actions} actions."
