import order67_lean.master.Validity128

/-! Checked branch trees for catalogue batch 11. -/
namespace Erdos151.Order67.Master.Price128
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def forest11 : List (List Tree) := [
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  []]

private theorem checked11 : batch batch11 forest11 = true := by decide +kernel

theorem cover11 : ∀ g ∈ batch11, Valid g := batch_ok _ _ checked11

end Erdos151.Order67.Master.Price128
