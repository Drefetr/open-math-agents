import Order67G11TwentyOneRegion1
import Order67G11TwentyOneRegion2
import Order67G11TwentyOneRegion3
import Order67G11TwentyOneRegion4
import Order67G11TwentyOneRegion5
import Order67G11TwentyOneRegion6
import Order67G11TwentyOneRegion7
import Order67G11TwentyOneRegion8
import Order67G11TwentyOneRegion9
import Order67G11TwentyOneRegion10
import Order67G11TwentyOneRegion11
import Order67G11TwentyOneRegion12

/-! Each possible lower bound has a collection of offers covering the
actual number of vertices of bare degree at least eleven. -/
namespace Erdos151.Order67.G11.TwentyOne

def Covered (r : Requirement) : Prop :=
  ∀ x : Nat, x ≤ 21 → ∃ T, Valid T r ∧ population T r x < 0

theorem of_offers {r : Requirement} (S : List Offer) (valid : ∀ T ∈ S, Valid T r)
    (check : (List.range 22).all fun x => S.any (fun T =>
      decide (population T r x ≤ -2332))) : Covered r := by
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
  apply of_offers [Region9.cert, Region10.cert, Region11.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region9.valid
    · exact Region10.valid
    · exact Region11.valid
  · decide +kernel

theorem coversE : Covered reqE := by
  apply of_offers [Region12.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact Region12.valid
  · decide +kernel

#print axioms coversA
#print axioms coversB
#print axioms coversC
#print axioms coversD
#print axioms coversE
end Erdos151.Order67.G11.TwentyOne
