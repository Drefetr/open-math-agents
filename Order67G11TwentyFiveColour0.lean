import Order67G11TwentyFiveColourData

/-! Certificate for comparison size 326 with 0 to 25 heavy vertices. -/
namespace Erdos151.Order67.G11.TwentyFive.Colour.C0
set_option maxHeartbeats 0
set_option maxRecDepth 240000

theorem valid : Valid cert := by
  constructor
  · decide +kernel
  · decide +kernel
  · intro f
    change mixedSteps (L.prices false) = true
    decide +kernel
  · decide +kernel
  · rfl

theorem neg {x : Nat} (lo : 0 ≤ x) (hi : x ≤ 25) : population cert x 326 78 < 0 := by
  have all : (List.range 26).all (fun i => decide (population cert (0+i) 326 78 < 0)) = true := by
    decide +kernel
  have one := List.all_eq_true.mp all (x-0) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at one
  exact of_decide_eq_true one

#print axioms valid
#print axioms neg
end Erdos151.Order67.G11.TwentyFive.Colour.C0
