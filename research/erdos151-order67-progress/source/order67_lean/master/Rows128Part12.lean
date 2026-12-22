import order67_lean.master.Validity128

/-! Checked branch trees for catalogue batch 12. -/
namespace Erdos151.Order67.Master.Price128
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def forest12 : List (List Tree) := [
  [],
  [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
  [],
  [(.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 1 (.fork 0 3 .leaf .leaf) .leaf) .leaf) .leaf) (.fork 3 2 .leaf .leaf)), (.fork 5 1 (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) .leaf) .leaf) .leaf) .leaf), .leaf, (.fork 6 1 (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) .leaf) .leaf) .leaf) .leaf), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 3 .leaf .leaf) .leaf) .leaf) .leaf) .leaf), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf (.fork 8 1 .leaf .leaf)), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 (.fork 8 1 (.fork 6 1 (.fork 5 1 (.fork 0 2 .leaf .leaf) (.fork 0 3 .leaf .leaf)) (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 5 3 .leaf .leaf))) (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 8 3 .leaf .leaf)) (.fork 8 2 .leaf .leaf))) (.fork 8 1 (.fork 6 1 (.fork 5 3 .leaf .leaf) .leaf) (.fork 6 2 .leaf .leaf))), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf],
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
  [],
  [],
  [],
  [(.fork 5 1 (.fork 3 1 (.fork 2 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 2 3 .leaf .leaf) (.fork 2 2 (.fork 0 3 .leaf .leaf) .leaf)))) (.fork 2 1 (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) (.fork 3 2 .leaf .leaf))))) (.fork 3 1 (.fork 2 1 (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf) (.fork 5 2 .leaf .leaf)))) (.fork 2 1 (.fork 0 1 (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 3 2 .leaf .leaf))) (.fork 0 1 (.fork 1 1 (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 5 2 .leaf .leaf)) (.fork 5 2 .leaf .leaf))))), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf .leaf), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 (.fork 6 1 (.fork 4 1 (.fork 3 3 .leaf .leaf) (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 4 3 .leaf .leaf) (.fork 4 2 (.fork 3 3 .leaf .leaf) .leaf)))) (.fork 4 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf))) (.fork 3 1 (.fork 2 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf)) (.fork 2 1 (.fork 6 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf)))) (.fork 6 1 (.fork 4 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 3 3 .leaf .leaf) .leaf))) (.fork 3 1 (.fork 2 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 4 3 .leaf .leaf) .leaf)) (.fork 2 1 (.fork 8 2 (.fork 4 3 .leaf .leaf) .leaf) .leaf))) (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 2 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf)) (.fork 3 1 (.fork 2 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf) .leaf)))), .leaf, .leaf, .leaf, (.fork 8 1 (.fork 2 1 .leaf .leaf) .leaf), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf .leaf), .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 7 1 .leaf .leaf), .leaf, .leaf, (.fork 8 1 (.fork 7 1 (.fork 6 1 (.fork 5 3 .leaf .leaf) (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf)))) (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 7 3 .leaf .leaf) (.fork 7 2 (.fork 5 3 .leaf .leaf) .leaf))) (.fork 5 1 (.fork 0 1 (.fork 7 3 .leaf .leaf) (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 0 1 (.fork 7 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf)))) (.fork 7 1 (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 5 3 .leaf .leaf) .leaf))) (.fork 5 1 (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 0 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) .leaf))) (.fork 6 1 (.fork 5 1 (.fork 0 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf)) (.fork 0 1 (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf) .leaf)) (.fork 5 1 (.fork 0 1 (.fork 8 2 (.fork 7 3 .leaf .leaf) .leaf) .leaf) .leaf)))), .leaf, .leaf, .leaf, .leaf, .leaf, (.fork 8 1 .leaf .leaf), .leaf, .leaf, .leaf, (.fork 7 1 .leaf .leaf), .leaf, .leaf, (.fork 8 1 .leaf .leaf), .leaf, .leaf, (.fork 8 1 .leaf .leaf), .leaf, .leaf, .leaf],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(.fork 5 1 (.fork 3 1 (.fork 2 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 2 3 .leaf .leaf) (.fork 2 2 (.fork 0 3 .leaf .leaf) .leaf)))) (.fork 2 1 (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf) (.fork 3 2 .leaf .leaf))))) (.fork 3 1 (.fork 2 1 (.fork 0 1 (.fork 1 2 .leaf .leaf) (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 2 3 .leaf .leaf) .leaf) (.fork 5 2 .leaf .leaf)))) (.fork 2 1 (.fork 0 1 (.fork 1 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf)) (.fork 1 1 (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 3 2 .leaf .leaf))) (.fork 0 1 (.fork 1 1 (.fork 5 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 5 2 .leaf .leaf)) (.fork 5 2 .leaf .leaf))))), .leaf, .leaf, .leaf, (.fork 6 1 .leaf .leaf), .leaf, (.fork 5 1 .leaf .leaf), .leaf, (.fork 6 1 .leaf .leaf), .leaf, (.fork 6 1 .leaf .leaf), (.fork 6 1 .leaf .leaf), .leaf, .leaf, .leaf, (.fork 8 1 .leaf .leaf), (.fork 8 1 (.fork 6 1 (.fork 3 1 (.fork 2 3 .leaf .leaf) (.fork 2 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 3 3 .leaf .leaf) (.fork 3 2 (.fork 2 3 .leaf .leaf) .leaf)))) (.fork 3 1 (.fork 2 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 2 3 .leaf .leaf) .leaf))) (.fork 2 1 (.fork 4 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf)) (.fork 4 1 (.fork 6 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 6 2 .leaf .leaf))))) (.fork 6 1 (.fork 3 1 (.fork 2 1 (.fork 4 2 .leaf .leaf) (.fork 4 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 2 3 .leaf .leaf) .leaf))) (.fork 2 1 (.fork 4 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 3 3 .leaf .leaf) .leaf)) (.fork 4 1 (.fork 8 2 (.fork 3 3 .leaf .leaf) .leaf) (.fork 8 2 .leaf .leaf)))) (.fork 3 1 (.fork 2 1 (.fork 4 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 4 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 6 2 .leaf .leaf))) (.fork 2 1 (.fork 4 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 .leaf .leaf)) (.fork 8 2 .leaf .leaf))))), .leaf, .leaf, (.fork 8 1 .leaf .leaf), (.fork 8 1 (.fork 2 1 .leaf .leaf) .leaf), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), (.fork 8 1 .leaf .leaf), .leaf, .leaf, (.fork 8 1 .leaf .leaf), .leaf, (.fork 8 1 .leaf .leaf), (.fork 8 1 .leaf .leaf), .leaf, .leaf, (.fork 6 1 .leaf .leaf), .leaf, (.fork 6 1 .leaf .leaf), (.fork 8 1 .leaf .leaf), .leaf, (.fork 8 1 (.fork 6 1 (.fork 5 1 (.fork 0 3 .leaf .leaf) (.fork 0 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 5 3 .leaf .leaf) (.fork 5 2 (.fork 0 3 .leaf .leaf) .leaf)))) (.fork 5 1 (.fork 0 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 7 1 (.fork 6 3 .leaf .leaf) (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf)) (.fork 7 1 (.fork 6 2 (.fork 5 3 .leaf .leaf) .leaf) (.fork 6 2 .leaf .leaf))))) (.fork 6 1 (.fork 5 1 (.fork 0 1 (.fork 7 2 .leaf .leaf) (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 0 3 .leaf .leaf) .leaf))) (.fork 0 1 (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 5 3 .leaf .leaf) .leaf)) (.fork 7 1 (.fork 8 2 (.fork 5 3 .leaf .leaf) .leaf) (.fork 8 2 .leaf .leaf)))) (.fork 5 1 (.fork 0 1 (.fork 7 1 (.fork 8 3 .leaf .leaf) (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf)) (.fork 7 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 6 2 .leaf .leaf))) (.fork 0 1 (.fork 7 1 (.fork 8 2 (.fork 6 3 .leaf .leaf) .leaf) (.fork 8 2 .leaf .leaf)) (.fork 8 2 .leaf .leaf))))), .leaf, .leaf, (.fork 8 1 .leaf .leaf), .leaf, (.fork 8 1 .leaf .leaf), (.fork 8 1 .leaf (.fork 6 1 .leaf .leaf)), .leaf, .leaf, (.fork 8 1 .leaf .leaf), (.fork 6 1 .leaf .leaf), .leaf, .leaf, (.fork 8 1 .leaf .leaf), (.fork 8 1 .leaf .leaf), .leaf, (.fork 8 1 .leaf .leaf), .leaf, .leaf, .leaf]]

private theorem checked12 : batch batch12 forest12 = true := by decide +kernel

theorem cover12 : ∀ g ∈ batch12, Valid g := batch_ok _ _ checked12

end Erdos151.Order67.Master.Price128
