import Order67G11RankTwoStage
import Lean.Util.CollectAxioms

/-! Check every declaration in the project modules and the upstream
reductions imported by the alternative rank reduction, including private declarations. -/
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 16000

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    unless ["Order67", "ResidualComparison", "RootedSpokeExtension", "OMAReductions."].any
        (fun prefixName => mod.toString.startsWith prefixName) do continue
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let data := env.header.moduleData[idx.toNat]!
    IO.println s!"MODULE {mod} {data.constNames.size}"
    modules := modules + 1
    for decl in data.constNames do
      for ax in ← collectAxioms decl do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"
      checked := checked + 1
  IO.println s!"VERIFIED {modules} modules and {checked} constants"

open Erdos151.Order67
#check safe_fourteen_thirteen_high_two_stage_by_rank
#check safe_fourteen_thirteen_high_via_ranks
#check transversal_thirteen_high_via_ranks
#check safe_fourteen_of_thirteen_high_remaining_two_ranks
#check thirteen_high_rank_eleven_bare_degree_le_ten_round4
#print axioms safe_fourteen_thirteen_high_two_stage_by_rank
#print axioms safe_fourteen_thirteen_high_via_ranks
#print axioms transversal_thirteen_high_via_ranks
#print axioms safe_fourteen_of_thirteen_high_remaining_two_ranks
#print axioms thirteen_high_rank_eleven_bare_degree_le_ten_round4
