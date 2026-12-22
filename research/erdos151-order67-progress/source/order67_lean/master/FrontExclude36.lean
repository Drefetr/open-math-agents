import order67_lean.master.FrontUse36
import order67_lean.master.Prices36Front1
import order67_lean.master.Prices36Front2
import order67_lean.master.Prices36Front3
import order67_lean.master.Prices36Front4
import order67_lean.master.Prices36Front5
import order67_lean.master.Prices36Front6
import order67_lean.master.Prices36Front7
import order67_lean.master.Prices36Front8

/-! A large marked cut at 36 highs leaves only low excess,
with at most three exposed vertices at excess 22. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Front36
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem valid36 :
    ∀ v ∈ [price1,price2,price3,price4,price5,price6,price7,price8], Certified v := by
  intro v h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨p36_front1,rfl,rfl,rfl,by decide +kernel,p36_front1_checked,
      p36_front1_private,by rw [p36_front1_upper]; decide⟩
  · exact ⟨p36_front2,rfl,rfl,rfl,by decide +kernel,p36_front2_checked,
      p36_front2_private,by rw [p36_front2_upper]; decide⟩
  · exact ⟨p36_front3,rfl,rfl,rfl,by decide +kernel,p36_front3_checked,
      p36_front3_private,by rw [p36_front3_upper]; decide⟩
  · exact ⟨p36_front4,rfl,rfl,rfl,by decide +kernel,p36_front4_checked,
      p36_front4_private,by rw [p36_front4_upper]; decide⟩
  · exact ⟨p36_front5,rfl,rfl,rfl,by decide +kernel,p36_front5_checked,
      p36_front5_private,by rw [p36_front5_upper]; decide⟩
  · exact ⟨p36_front6,rfl,rfl,rfl,by decide +kernel,p36_front6_checked,
      p36_front6_private,by rw [p36_front6_upper]; decide⟩
  · exact ⟨p36_front7,rfl,rfl,rfl,by decide +kernel,p36_front7_checked,
      p36_front7_private,by rw [p36_front7_upper]; decide⟩
  · exact ⟨p36_front8,rfl,rfl,rfl,by decide +kernel,p36_front8_checked,
      p36_front8_private,by rw [p36_front8_upper]; decide⟩

theorem residual_many36 {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 36)
    (floor : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 32) (db : debt G ≤ 57)
    (many : 8 ≤ crossing G) :
    remaining (supportSize G) (count (exposed G)) (exc (J G)) (debt G) :=
  apply_prices a l f stop done eq floor hi db many valid36

#print axioms residual_many36
end Erdos151.Order67.Master
