import order67_lean.hall27.Hall
import order67_lean.hall27.EightCharge
import order67_lean.hall27.EightTrial
import order67_lean.hall27.Nine
import order67_lean.hall27.QuadLink
import order67_lean.hall27.SixShape

/-! Only two cells of the private-group calculation need further finite
proofs. All three residual propositions are independent of the ambient G. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

theorem ten_seven {F : Host} {A W : Set67} {B : V → Set67}
    (h : GroupData F A W B) (d : count A = 10) (z : count W = 7) :
    budget A B ≤ 30 :=
  seven_of_repeat (quad_repeat Quad.Data.impossible) h d z

theorem table (density : TripleBound) (masks : NoEightMasks) (quads : NoFourBases) :
    GroupTable := by
  refine ⟨?_,fun h d => nine h d,?_,fun h d => eleven h d⟩
  · intro F A W B h d
    have a := base_alpha h
    rw [d] at a
    exact ⟨alpha_five h.triangleFree W a, fun z =>
      eight_charge NineData.impossible masks h d z
        (density17 (star_bound density) h.triangleFree a z)⟩
  · intro F A W B h d
    exact ⟨fun z => Int.le_trans (ten_eight h d z) (by decide), ten_seven h d,
      six_bound (noFour_of_minimal (noFourMinimal_of_bases quads)) h d⟩

theorem hall27 (density : TripleBound) (masks : NoEightMasks) (quads : NoFourBases)
    (G : Host) : Exterior41.Hall27 G := hall_of_table (table density masks quads) G

end Erdos151.Order67.LocalHall
