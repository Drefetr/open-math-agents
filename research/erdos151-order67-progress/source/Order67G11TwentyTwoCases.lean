import Order67G11TwentyTwoRegion1
import Order67G11TwentyTwoRegion2
import Order67G11TwentyTwoRegion3
import Order67G11TwentyTwoRegion4
import Order67G11TwentyTwoRegion5
import Order67G11TwentyTwoRegion6
import Order67G11TwentyTwoRegion7
import Order67G11TwentyTwoRegion8
import Order67G11TwentyTwoRegion9
import Order67G11TwentyTwoRegion10
import Order67G11TwentyTwoRegion11
import Order67G11TwentyTwoRegion12
import Order67G11TwentyTwoRegion13
import Order67G11TwentyTwoRegion14

/-! Each possible lower bound has a collection of offers covering the
actual number of vertices of bare degree at least eleven. -/
namespace Erdos151.Order67.G11.TwentyTwo

def Covered (r : Requirement) : Prop :=
  ∀ x : Nat, x ≤ 22 → ∃ T, Valid T r ∧ population T r x < 0

theorem of_offers {r : Requirement} (S : List Offer) (valid : ∀ T ∈ S, Valid T r)
    (check : (List.range 23).all fun x => S.any (fun T =>
      decide (population T r x ≤ -1512))) : Covered r := by
  intro x hx
  obtain ⟨T,hT,le⟩ := List.any_eq_true.mp (checked_entry check hx)
  exact ⟨T,valid T hT,Int.lt_of_le_of_lt (of_decide_eq_true le) (by decide)⟩

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem coversA : Covered reqA := by
  apply of_offers [Region1.cert, Region2.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Region1.valid
    · exact Region2.valid
  · decide +kernel

theorem coversB : Covered reqB := by
  apply of_offers [Region3.cert, Region4.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Region3.valid
    · exact Region4.valid
  · decide +kernel

theorem coversC : Covered reqC := by
  apply of_offers [Region5.cert, Region6.cert, Region7.cert, Region8.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Region5.valid
    · exact Region6.valid
    · exact Region7.valid
    · exact Region8.valid
  · decide +kernel

theorem coversD : Covered reqD := by
  apply of_offers [Region9.cert, Region10.cert, Region11.cert, Region12.cert, Region13.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact Region9.valid
    · exact Region10.valid
    · exact Region11.valid
    · exact Region12.valid
    · exact Region13.valid
  · decide +kernel

theorem coversE : Covered reqE := by
  apply of_offers [Region14.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact Region14.valid
  · decide +kernel

#print axioms coversA
#print axioms coversB
#print axioms coversC
#print axioms coversD
#print axioms coversE
end Erdos151.Order67.G11.TwentyTwo
