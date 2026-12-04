import Order67ElevenAnchorProfileCase4
import Order67ElevenAnchorProfileCase5
import Order67ElevenAnchorProfileCase6A
import Order67ElevenAnchorProfileCase6E7V71
import Order67ElevenAnchorProfileCase6E7V72
import Order67ElevenAnchorProfileCase6E7V73
import Order67ElevenAnchorProfileCase6E8V71
import Order67ElevenAnchorProfileCase6E8V72
import Order67ElevenAnchorProfileCase6E8V73
import Order67ElevenAnchorProfileCase6B2

/-! Combine the finite arithmetic profile cases. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E7 (effective z e c0 c1 c2 c3 : Nat)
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
    (heexact : e = 7) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨_, _, hlo, _⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  have h : effective = 71 ∨ effective = 72 ∨ effective = 73 := by omega
  rcases h with h | h | h
  · exact eleven_anchor_profiles73_case6E7V71 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h
  · exact eleven_anchor_profiles73_case6E7V72 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h
  · exact eleven_anchor_profiles73_case6E7V73 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h


set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E8 (effective z e c0 c1 c2 c3 : Nat)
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
    (heexact : e = 8) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨_, _, hlo, _⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  have h : effective = 71 ∨ effective = 72 ∨ effective = 73 := by omega
  rcases h with h | h | h
  · exact eleven_anchor_profiles73_case6E8V71 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h
  · exact eleven_anchor_profiles73_case6E8V72 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h
  · exact eleven_anchor_profiles73_case6E8V73 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h


set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6B1 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  have h : e = 7 ∨ e = 8 := by omega
  rcases h with h | h
  · exact eleven_anchor_profiles73_case6E7 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb h
  · exact eleven_anchor_profiles73_case6E8 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb h


set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6B (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  by_cases h : e ≤ 8
  · exact eleven_anchor_profiles73_case6B1 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase h
  · have h9 : 9 ≤ e := by omega
    exact eleven_anchor_profiles73_case6B2 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase h9


set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  by_cases he : e = 6
  · exact eleven_anchor_profiles73_case6A effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase he
  · have hlo : 7 ≤ e := by
      subst z
      norm_num [elevenAnchorResidualEdgeFloor] at hedges
      omega
    exact eleven_anchor_profiles73_case6B effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hlo


set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_arithmetic (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, _, _⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  have hzcase : z = 4 ∨ z = 5 ∨ z = 6 := by omega
  rcases hzcase with h | h | h
  exact eleven_anchor_profiles73_case4 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint h
  exact eleven_anchor_profiles73_case5 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint h
  exact eleven_anchor_profiles73_case6 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint h


end Erdos151.Order67
