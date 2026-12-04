import Order67ElevenAnchorProfileData

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eleven_finite_6_7_73 :
    ∀ a b c : Fin 12,
      let x := a.val
      let y := b.val
      let w := c.val
      let u := 11 - (x+y+w)
      x+y+w ≤ 11 →
      x+2*y+3*w ≤ 50 →
      73+(x+2*y+3*w) = 100 →
      14+3*y+6*w ≤ 72 →
      14+3*y+6*w+6 ≤ 72+2*u+min 2 1*x →
      [73,6,7,u,x,y,w] ∈ elevenAnchorProfiles73 := by
  decide +kernel


set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E7V73 (effective z e c0 c1 c2 c3 : Nat)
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
    (hbexact : effective = 73) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  subst z
  subst e
  subst effective
  norm_num [elevenAnchorResidualEdgeFloor, elevenAnchorRefinedSaturatedCost] at *
  have hc1 : c1 < 12 := by omega
  have hc2 : c2 < 12 := by omega
  have hc3 : c3 < 12 := by omega
  have hc0 : c0 = 11 - (c1 + c2 + c3) := by omega
  have hf := eleven_finite_6_7_73 ⟨c1,hc1⟩ ⟨c2,hc2⟩ ⟨c3,hc3⟩
  norm_num at hf
  rw [hc0]
  exact hf (by omega) (by omega) (by omega) (by omega) (by omega)

end Erdos151.Order67
