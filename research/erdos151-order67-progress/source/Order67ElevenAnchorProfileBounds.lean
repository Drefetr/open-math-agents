import Order67ElevenAnchorRefinedProfiles
import Order67ElevenAnchorResidualDensity

/-! Exact numeric profiles at effective count at most 73. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0 in
theorem eleven_anchor_profile_residue_range (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2) :
    4 ≤ z ∧ z ≤ 6 ∧ 71 ≤ effective ∧ e ≤ 10 := by
  interval_cases z <;> by_cases he : e = 6
  all_goals try subst e
  all_goals simp_all [elevenAnchorResidualEdgeFloor, elevenAnchorRefinedSaturatedCost, Nat.max_def] <;> omega

end Erdos151.Order67
