import order67_lean.master.Validity124

/-! Checked branch trees for catalogue batch 10. -/
namespace Erdos151.Order67.Master.Price124
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def forest10 : List (List Tree) := [
  [.leaf, .leaf],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 0 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf],
  [.leaf],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, (.fork 8 2 .leaf .leaf), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf],
  [.leaf],
  [.leaf],
  [.leaf],
  [.leaf, .leaf, .leaf, .leaf, (.fork 8 2 .leaf .leaf), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf],
  [.leaf],
  [.leaf],
  [],
  [],
  [.leaf],
  [],
  [],
  [.leaf],
  [.leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf],
  [.leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf],
  [.leaf],
  [.leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]]

private theorem checked10 : batch batch10 forest10 = true := by decide +kernel

theorem cover10 : ∀ g ∈ batch10, Valid g := batch_ok _ _ checked10

end Erdos151.Order67.Master.Price124
