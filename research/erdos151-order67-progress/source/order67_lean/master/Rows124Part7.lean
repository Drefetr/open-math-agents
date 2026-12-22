import order67_lean.master.Validity124

/-! Checked branch trees for catalogue batch 7. -/
namespace Erdos151.Order67.Master.Price124
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def forest7 : List (List Tree) := [
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf],
  [.leaf, .leaf],
  [.leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [.leaf],
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf],
  [],
  [.leaf],
  [.leaf, .leaf, .leaf, (.fork 0 1 .leaf (.fork 4 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, (.fork 0 1 .leaf (.fork 4 1 .leaf .leaf)), (.fork 5 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 5 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf]]

private theorem checked7 : batch batch7 forest7 = true := by decide +kernel

theorem cover7 : ∀ g ∈ batch7, Valid g := batch_ok _ _ checked7

end Erdos151.Order67.Master.Price124
