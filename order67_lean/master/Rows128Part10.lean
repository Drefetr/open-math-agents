import order67_lean.master.Validity128

/-! Checked branch trees for catalogue batch 10. -/
namespace Erdos151.Order67.Master.Price128
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def forest10 : List (List Tree) := [
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]]

private theorem checked10 : batch batch10 forest10 = true := by decide +kernel

theorem cover10 : ∀ g ∈ batch10, Valid g := batch_ok _ _ checked10

end Erdos151.Order67.Master.Price128
