import order67_lean.master.Validity128

/-! Checked branch trees for catalogue batch 4. -/
namespace Erdos151.Order67.Master.Price128
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def forest4 : List (List Tree) := [
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]]

private theorem checked4 : batch batch4 forest4 = true := by decide +kernel

theorem cover4 : ∀ g ∈ batch4, Valid g := batch_ok _ _ checked4

end Erdos151.Order67.Master.Price128
