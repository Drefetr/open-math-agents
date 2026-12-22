import Order67ElevenAnchorProfileData

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E7V71 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 7)
    (hbexact : effective = 71) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at * <;> first
      | omega
      | have hc2bound : c2 ≤ 11 := by omega
        interval_cases c2 <;> omega

end Erdos151.Order67
