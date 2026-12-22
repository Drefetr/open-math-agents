import Order67G11TwentyFiveColourData

/-! Certificate for comparison size 328 or larger with 14 to 25 heavy vertices. -/
namespace Erdos151.Order67.G11.TwentyFive.Colour.C5
set_option maxHeartbeats 0
set_option maxRecDepth 240000

private theorem pairsOk : Pure.checkPairs L rebate = true := by decide +kernel
private theorem marksOk : TwentyFour.Clip.marks L = true := by decide +kernel
private theorem steps : mixedSteps (L.prices false) = true := by decide +kernel
private theorem profiles : scan cert = true := by decide +kernel

theorem valid : Valid cert := ⟨pairsOk, marksOk, fun _ => steps, profiles, rfl⟩

theorem neg {x : Nat} (lo : 14 ≤ x) (hi : x ≤ 25) : population cert x 328 0 < 0 := by
  have all : (List.range 12).all (fun i => decide (population cert (14+i) 328 0 < 0)) = true := by
    decide +kernel
  have one := List.all_eq_true.mp all (x-14) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at one
  exact of_decide_eq_true one

#print axioms valid
#print axioms neg
end Erdos151.Order67.G11.TwentyFive.Colour.C5
