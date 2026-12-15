import Order67G11TwentyFiveColour0
import Order67G11TwentyFiveColour1
import Order67G11TwentyFiveColour2
import Order67G11TwentyFiveColour3
import Order67G11TwentyFiveColour4
import Order67G11TwentyFiveColour5

/-! At 326 and 327 comparison edges the square caps come from the pair
table. Beyond that threshold the certificates omit the square term. -/
namespace Erdos151.Order67.G11.TwentyFive.Colour
set_option maxRecDepth 32000

private theorem extend {T : Offer} {x E s : Nat} (hi : 328 ≤ E)
    (scale : T.width = 10000000) (free : T.square = 0) (neg : population T x 328 0 < 0) :
    population T x E s < 0 := by
  unfold population at neg ⊢
  rw [free,scale] at neg ⊢
  omega

theorem coverage {x E s : Nat} (hx : x ≤ 25) (he : 326 ≤ E)
    (sq0 : E = 326 → s = 78) (sq1 : E = 327 → s = 115) :
    ∃ T, Valid T ∧ population T x E s < 0 := by
  by_cases h : E = 326
  · subst E
    rw [sq0 rfl]
    exact ⟨_,C0.valid,C0.neg (Nat.zero_le x) hx⟩
  by_cases nextE : E = 327
  · subst E
    rw [sq1 rfl]
    by_cases lo : x ≤ 8
    · exact ⟨_,C1.valid,C1.neg (Nat.zero_le x) lo⟩
    by_cases mid : x ≤ 19
    · exact ⟨_,C2.valid,C2.neg (by omega) mid⟩
    exact ⟨_,C3.valid,C3.neg (by omega) hx⟩
  have hi : 328 ≤ E := by omega
  by_cases lo : x ≤ 13
  · exact ⟨_,C4.valid,extend hi rfl rfl (C4.neg (Nat.zero_le x) lo)⟩
  exact ⟨_,C5.valid,extend hi rfl rfl (C5.neg (by omega) hx)⟩

#print axioms coverage
end Erdos151.Order67.G11.TwentyFive.Colour
