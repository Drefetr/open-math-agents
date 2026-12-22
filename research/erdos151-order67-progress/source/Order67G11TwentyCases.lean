import Order67G11TwentyRegion1
import Order67G11TwentyRegion2
import Order67G11TwentyRegion3
import Order67G11TwentyRegion4
import Order67G11TwentyRegion5
import Order67G11TwentyRegion6
import Order67G11TwentyRegion7
import Order67G11TwentyRegion8
import Order67G11TwentyRegion9
import Order67G11TwentyRegion10
import Order67G11TwentyRegion11

/-! Each possible lower bound has a collection of offers covering the
actual number of vertices of bare degree at least eleven. -/
namespace Erdos151.Order67.G11.Twenty

def Covered (r : Requirement) : Prop :=
  ∀ x : Nat, x ≤ 20 → ∃ T, Valid T r ∧ population T r x < 0

theorem of_offers {r : Requirement} (S : List Offer) (valid : ∀ T ∈ S, Valid T r)
    (check : (List.range 21).all fun x => S.any (fun T =>
      decide (population T r x ≤ -3371))) : Covered r := by
  intro x hx
  obtain ⟨T,hT,le⟩ := List.any_eq_true.mp (checked_entry check hx)
  exact ⟨T,valid T hT,Int.lt_of_le_of_lt (of_decide_eq_true le) (by decide)⟩

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem coversA : Covered reqA := by
  apply of_offers [Region1.cert, Region2.cert, Region3.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region1.valid
    · exact Region2.valid
    · exact Region3.valid
  · decide +kernel

theorem coversB : Covered reqB := by
  apply of_offers [Region4.cert, Region5.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Region4.valid
    · exact Region5.valid
  · decide +kernel

theorem coversC : Covered reqC := by
  apply of_offers [Region6.cert, Region7.cert, Region8.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region6.valid
    · exact Region7.valid
    · exact Region8.valid
  · decide +kernel

theorem coversD : Covered reqD := by
  apply of_offers [Region9.cert, Region10.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Region9.valid
    · exact Region10.valid
  · decide +kernel

theorem coversE : Covered reqE := by
  apply of_offers [Region11.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact Region11.valid
  · decide +kernel

#print axioms coversA
#print axioms coversB
#print axioms coversC
#print axioms coversD
#print axioms coversE
end Erdos151.Order67.G11.Twenty
