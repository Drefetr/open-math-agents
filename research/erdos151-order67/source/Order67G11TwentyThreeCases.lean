import Order67G11TwentyThreeRegion1
import Order67G11TwentyThreeRegion2
import Order67G11TwentyThreeRegion3
import Order67G11TwentyThreeRegion4
import Order67G11TwentyThreeRegion5
import Order67G11TwentyThreeRegion6
import Order67G11TwentyThreeRegion7
import Order67G11TwentyThreeRegion8
import Order67G11TwentyThreeRegion9
import Order67G11TwentyThreeRegion10
import Order67G11TwentyThreeRegion11
import Order67G11TwentyThreeRegion12
import Order67G11TwentyThreeRegion13

/-! Each lower bound has offers for all possible heavy-vertex counts.
Regenerate with python Order67G11TwentyThreeVerify.py --write. -/
namespace Erdos151.Order67.G11.TwentyThree

def Covered (r : Requirement) : Prop :=
  ∀ x : Nat, x ≤ 23 → ∃ T, Valid T r ∧ population T r x < 0

theorem of_offers {r : Requirement} (S : List Offer) (valid : ∀ T ∈ S, Valid T r)
    (check : (List.range 24).all fun x => S.any (fun T =>
      decide (population T r x < 0))) : Covered r := by
  intro x hx
  obtain ⟨T,hT,neg⟩ := List.any_eq_true.mp (checked_entry check hx)
  exact ⟨T,valid T hT,of_decide_eq_true neg⟩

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

theorem coversC : Covered reqC := by
  apply of_offers [Region4.cert, Region5.cert, Region6.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region4.valid
    · exact Region5.valid
    · exact Region6.valid
  · decide +kernel

theorem coversD : Covered reqD := by
  apply of_offers [Region7.cert, Region8.cert, Region9.cert, Region10.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Region7.valid
    · exact Region8.valid
    · exact Region9.valid
    · exact Region10.valid
  · decide +kernel

theorem coversE : Covered reqE := by
  apply of_offers [Region11.cert, Region12.cert, Region13.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region11.valid
    · exact Region12.valid
    · exact Region13.valid
  · decide +kernel

#print axioms coversA
#print axioms coversC
#print axioms coversD
#print axioms coversE
end Erdos151.Order67.G11.TwentyThree
