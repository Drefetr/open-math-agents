import Mathlib.Tactic.FinCases
import Order67RootCoverageGroup250
import Order67RootCoverageGroup250Raw

/-! Bind the raw-budget input graphs to the represented rooted graphs. -/
namespace Erdos151.Order67

open RootCoverageGroup250 (neighbors representativeRows)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem group250_mask_matches_representative (k : Fin 8) :
    ∀ i : Fin 14, rootMaskCode (neighbors (representativeRows k) i) = group250Mask k i := by
  fin_cases k <;> decide +kernel

end Erdos151.Order67
