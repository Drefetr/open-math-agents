import Order67FourFiveEighteenCNF
import Order67ResidualTwelveExactAtlasData
import Std.Sat.CNF.Dimacs

/-! Export the exact formulas used by the eighteen-vertex crossing proof. -/

open Erdos151.Order67 Std.Sat

def main (args : List String) : IO Unit := do
  let [directory] := args
    | throw (IO.userError "Expected an output directory")
  let path := System.FilePath.mk directory
  IO.FS.createDirAll path
  for (far, i) in residualTwelveExactAtlasRows.zipIdx do
    for (widths, j) in eighteenCutWidths.zipIdx do
      IO.FS.writeFile (path / s!"exterior-{i}-width-{j}.cnf") (eighteenCutFormula far widths).dimacs
