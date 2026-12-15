import Order67G11NineteenRegion1
import Order67G11NineteenRegion2
import Order67G11NineteenRegion3
import Order67G11NineteenRegion4
import Order67G11NineteenRegion5
import Order67G11NineteenRegion6
import Order67G11NineteenRegion7

/-! Coverage of all pairs of actual sizes. The definition uses the same
certificate for the local inequalities and the total population count. -/
namespace Erdos151.Order67.G11.Nineteen
open Band

def regions : List Certificate :=
  [Region1.cert, Region2.cert, Region3.cert, Region4.cert, Region5.cert, Region6.cert, Region7.cert]

theorem region_valid {T : Certificate} (h : T ∈ regions) : Valid T 19 childTable := by
  simp only [regions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Region1.valid
  · exact Region2.valid
  · exact Region3.valid
  · exact Region4.valid
  · exact Region5.valid
  · exact Region6.valid
  · exact Region7.valid

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem covers : (List.range 20).all (fun x => (List.range 68).all (fun r =>
    decide (r < 15) || regions.any (fun T => decide (population T 19 x r ≤ -1622)))) = true := by
  decide +kernel

theorem choose_region {x r : Nat} (hx : x ≤ 19) (hl : 15 ≤ r) (hr : r ≤ 67) :
    ∃ T, Valid T 19 childTable ∧ population T 19 x r < 0 := by
  have ok := checked_entry (checked_entry covers hx) hr
  rw [decide_eq_false (Nat.not_lt.mpr hl),Bool.false_or] at ok
  obtain ⟨T,mem,le⟩ := List.any_eq_true.mp ok
  exact ⟨T,region_valid mem,Int.lt_of_le_of_lt (of_decide_eq_true le) (by decide)⟩

#print axioms choose_region
end Erdos151.Order67.G11.Nineteen
