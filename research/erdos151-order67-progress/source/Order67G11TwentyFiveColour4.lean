import Order67G11TwentyFiveColour1

/-! Certificate for comparison size 328 or larger with 0 to 13 heavy vertices. -/
namespace Erdos151.Order67.G11.TwentyFive.Colour.C4
set_option maxHeartbeats 0
set_option maxRecDepth 240000

-- The same offer covers the smaller values of X at 327 edges.
theorem valid : Valid cert := C1.valid

theorem neg {x : Nat} (lo : 0 ≤ x) (hi : x ≤ 13) : population cert x 328 0 < 0 := by
  have all : (List.range 14).all (fun i => decide (population cert (0+i) 328 0 < 0)) = true := by
    decide +kernel
  have one := List.all_eq_true.mp all (x-0) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at one
  exact of_decide_eq_true one

#print axioms valid
#print axioms neg
end Erdos151.Order67.G11.TwentyFive.Colour.C4
