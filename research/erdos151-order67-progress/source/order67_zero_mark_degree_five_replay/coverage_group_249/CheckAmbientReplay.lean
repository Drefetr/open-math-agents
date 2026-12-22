import Order67RootCoverageGroup249Ambient
import Std.Tactic.BVDecide.LRAT.Parser

/-! Replay both finite inputs to the physical topology-249 exclusion theorem. -/

open Erdos151.Order67.RootCoverageGroup249 Std.Tactic.BVDecide.LRAT

#print axioms outside_impossible_of_checked_trace
#print axioms Erdos151.Order67.spokeRawCutsCheck_sound

def main (args : List String) : IO Unit := do
  match args with
  | [filename] =>
      let proof ← loadLRATProof filename
      unless check proof formula249 do
        throw (IO.userError "The verified LRAT checker rejected the coverage trace")
      unless allRawCutsCheck do
        throw (IO.userError "At least one representative failed its raw-cut replay")
      IO.println "Topology 249: accepted the coverage trace and all 79 raw-cut replays"
  | _ => throw (IO.userError "Expected the path to the coverage LRAT")
