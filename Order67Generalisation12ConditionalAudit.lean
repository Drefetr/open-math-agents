import Order67Generalisation12Wide
import Lean.Util.CollectAxioms

/-! Check all declarations of the imported Order67 modules, including private helpers.
The log reports cached imports separately from fresh source verification. -/
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 16000

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    unless mod.toString.startsWith "Order67" do continue
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let data := env.header.moduleData[idx.toNat]!
    IO.println s!"MODULE {mod} {data.constNames.size}"
    modules := modules + 1
    for decl in data.constNames do
      let uses ← collectAxioms decl
      for ax in uses do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"
      checked := checked + 1
  IO.println s!"VERIFIED {modules} imported Order67 modules and {checked} constants"

#check Erdos151.Order67.safe_fourteen_thirteen_high_two_stage
#check Erdos151.Order67.transversal_thirteen_high_two_stage
#print axioms Erdos151.Order67.safe_fourteen_thirteen_high_two_stage
#print axioms Erdos151.Order67.transversal_thirteen_high_two_stage
#check Erdos151.Order67.safe_fourteen_thirteen_high_wide
#print axioms Erdos151.Order67.safe_fourteen_thirteen_high_wide
