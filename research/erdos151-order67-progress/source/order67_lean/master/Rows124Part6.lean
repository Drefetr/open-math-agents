import order67_lean.master.Validity124

/-! Checked branch trees for catalogue batch 6. -/
namespace Erdos151.Order67.Master.Price124
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def forest6 : List (List Tree) := [
  [.leaf, .leaf],
  [.leaf, .leaf],
  [.leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [.leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf],
  [],
  [.leaf],
  [.leaf],
  [.leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf],
  [.leaf, .leaf],
  [],
  [.leaf, .leaf],
  [],
  [.leaf, .leaf],
  [.leaf, .leaf, .leaf]]

private theorem checked6 : batch batch6 forest6 = true := by decide +kernel

theorem cover6 : ∀ g ∈ batch6, Valid g := batch_ok _ _ checked6

end Erdos151.Order67.Master.Price124
