import order67_lean.master.Validity124

/-! Checked branch trees for catalogue batch 5. -/
namespace Erdos151.Order67.Master.Price124
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def forest5 : List (List Tree) := [
  [.leaf, .leaf, .leaf],
  [],
  [.leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf],
  [.leaf],
  [.leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [],
  [.leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 4 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf],
  [.leaf],
  [.leaf],
  [.leaf],
  [],
  [],
  [.leaf, .leaf],
  [.leaf, .leaf, (.fork 6 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf (.fork 7 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 4 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]]

private theorem checked5 : batch batch5 forest5 = true := by decide +kernel

theorem cover5 : ∀ g ∈ batch5, Valid g := batch_ok _ _ checked5

end Erdos151.Order67.Master.Price124
