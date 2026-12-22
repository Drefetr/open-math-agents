import Order67G11TwentyFiveRegion1
import Order67G11TwentyFiveRegion2
import Order67G11TwentyFiveRegion3
import Order67G11TwentyFiveRegion4
import Order67G11TwentyFiveRegion5
import Order67G11TwentyFiveRegion6
import Order67G11TwentyFiveRegion7
import Order67G11TwentyFiveRegion8
import Order67G11TwentyFiveRegion9
import Order67G11TwentyFiveRegion10
import Order67G11TwentyFiveRegion11
import Order67G11TwentyFiveRegion12
import Order67G11TwentyFiveRegion13
import Order67G11TwentyFiveRegion14
import Order67G11TwentyFiveRegion15
import Order67G11TwentyFiveRegion16
import Order67G11TwentyFiveRegion17
import Order67G11TwentyFiveRegion18
import Order67G11TwentyFiveRegion19
import Order67G11TwentyFiveRegion20
import Order67G11TwentyFiveRegion21
import Order67G11TwentyFiveRegion22
import Order67G11TwentyFiveRegion23
import Order67G11TwentyFiveRegion24
import Order67G11TwentyFiveRegion25
import Order67G11TwentyFiveRegion26
import Order67G11TwentyFiveRegion27
import Order67G11TwentyFiveRegion28
import Order67G11TwentyFiveRegion29
import Order67G11TwentyFiveRegion30
import Order67G11TwentyFiveRegion31
import Order67G11TwentyFiveRegion32
import Order67G11TwentyFiveRegion33
import Order67G11TwentyFiveRegion34
import Order67G11TwentyFiveRegion35

/-! Every requirement has a checked offer for each possible number of
vertices of bare degree at least eleven. -/
namespace Erdos151.Order67.G11.TwentyFive

def Covered (r : Requirement) : Prop :=
  ∀ x : Nat, x ≤ 25 → ∃ T, Valid T r ∧ population T r x < 0

theorem of_offers {r : Requirement} (S : List Offer) (valid : ∀ T ∈ S, Valid T r)
    (check : (List.range 26).all fun x => S.any (fun T =>
      decide (population T r x < 0))) : Covered r := by
  intro x hx
  obtain ⟨T,hT,neg⟩ := List.any_eq_true.mp (checked_entry check hx)
  exact ⟨T,valid T hT,of_decide_eq_true neg⟩

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem coversW0 : Covered reqW0 := by
  apply of_offers [Region1.cert, Region2.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Region1.valid
    · exact Region2.valid
  · decide +kernel

theorem coversW1 : Covered reqW1 := by
  apply of_offers [Region3.cert, Region4.cert, Region5.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region3.valid
    · exact Region4.valid
    · exact Region5.valid
  · decide +kernel

theorem coversW2 : Covered reqW2 := by
  apply of_offers [Region6.cert, Region7.cert, Region8.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region6.valid
    · exact Region7.valid
    · exact Region8.valid
  · decide +kernel

theorem coversNO0 : Covered reqNO0 := by
  apply of_offers [Region9.cert, Region10.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Region9.valid
    · exact Region10.valid
  · decide +kernel

theorem coversNO1 : Covered reqNO1 := by
  apply of_offers [Region11.cert, Region12.cert, Region13.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region11.valid
    · exact Region12.valid
    · exact Region13.valid
  · decide +kernel

theorem coversNO2 : Covered reqNO2 := by
  apply of_offers [Region14.cert, Region15.cert, Region16.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region14.valid
    · exact Region15.valid
    · exact Region16.valid
  · decide +kernel

theorem coversM0 : Covered reqM0 := by
  apply of_offers [Region17.cert, Region18.cert, Region19.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region17.valid
    · exact Region18.valid
    · exact Region19.valid
  · decide +kernel

theorem coversM1 : Covered reqM1 := by
  apply of_offers [Region20.cert, Region21.cert, Region22.cert, Region23.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Region20.valid
    · exact Region21.valid
    · exact Region22.valid
    · exact Region23.valid
  · decide +kernel

theorem coversN0 : Covered reqN0 := by
  apply of_offers [Region24.cert, Region25.cert, Region26.cert, Region27.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Region24.valid
    · exact Region25.valid
    · exact Region26.valid
    · exact Region27.valid
  · decide +kernel

theorem coversN1 : Covered reqN1 := by
  apply of_offers [Region28.cert, Region29.cert, Region30.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region28.valid
    · exact Region29.valid
    · exact Region30.valid
  · decide +kernel

theorem coversL0 : Covered reqL0 := by
  apply of_offers [Region31.cert, Region32.cert, Region33.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact Region31.valid
    · exact Region32.valid
    · exact Region33.valid
  · decide +kernel

theorem coversE0 : Covered reqE0 := by
  apply of_offers [Region34.cert, Region35.cert]
  · intro T h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Region34.valid
    · exact Region35.valid
  · decide +kernel

#print axioms coversW0
#print axioms coversW1
#print axioms coversW2
#print axioms coversNO0
#print axioms coversNO1
#print axioms coversNO2
#print axioms coversM0
#print axioms coversM1
#print axioms coversN0
#print axioms coversN1
#print axioms coversL0
#print axioms coversE0
end Erdos151.Order67.G11.TwentyFive
