import Order67Generalisation12CompactCheck

/-! The H≤13 G12 score with the elementary q=55, cap-12 floor. -/

namespace Erdos151.Order67.G12.Luna

open Erdos151.Order67.G12

/-- At q=55 the q55 profile forces a high root, so deleting it lowers an H≤13
parent to at most twelve highs.  The remaining rows retain the G12 published floors. -/
def thirteenQ55Stage : Stage :=
  { fifteenStage with
    K := 13
    floors := #[20521, 21718, 21897, 24184, 25522, 26967, 28471] }

set_option maxRecDepth 180000
set_option maxHeartbeats 0

/-- Every legal local type is below the low/high row maxima for this cheaper q=55 input. -/
theorem thirteen_q55_stage_rows :
    scan thirteenQ55Stage (-9648) (-19788) = true := by
  decide

/-- The finite quadratic check for every actual high count through thirteen. -/
theorem thirteen_q55_stage_highs :
    highScan thirteenQ55Stage (-9648) (-19788) (-154236) = true := by
  decide

theorem thirteen_q55_stage_global_bound {H : Nat} (hH : H ≤ 13) :
    globalScore thirteenQ55Stage (-9648) (-19788) H ≤ -154236 := by
  exact global_bound_of_scan thirteen_q55_stage_highs hH

theorem thirteen_q55_stage_nonnegative_impossible {H : Nat} (hH : H ≤ 13)
    (hNonneg : 0 ≤ globalScore thirteenQ55Stage (-9648) (-19788) H) : False := by
  have hUpper := thirteen_q55_stage_global_bound hH
  omega

#print axioms thirteen_q55_stage_rows
#print axioms thirteen_q55_stage_highs
#print axioms thirteen_q55_stage_global_bound
#print axioms thirteen_q55_stage_nonnegative_impossible

end Erdos151.Order67.G12.Luna
