import Mathlib.Data.Finset.Basic

/-! Rank arithmetic for a high append at a five-spoke grade ten. -/

namespace Erdos151.Order67

/-- With one isolated mark and no grade ten of six or seven spokes, an
independent high append at a five-spoke grade ten reaches only a width-eight
XII. The variables z, q, d and s count the selected mark, selected grade
tens, selected deficit from eight, and off-center shortage. -/
theorem sole_isolate_five_spoke_ten_high_append_arithmetic
    {k w z q g d s : Nat}
    (hk : k ≤ 1) (hw : w ≤ 6 + 2 * k) (hz : z ≤ 1)
    (hGrade : g + 2 * z ≤ 10 * w) (hTens : g + z ≤ 9 * w + q)
    (hDeficit : w + 2 * q ≤ d + z) (hShortage : 2 * (1 - z) ≤ s)
    (hRaw : (if k = 0 then 74 else 84) + (8 - k) ≤ 5 * (11 + k - w) + g)
    (hMarked : (if k = 0 then 74 else 84) + (5 - k) + d + s ≤
      5 * (11 + k) + 28 + w) :
    k = 1 ∧ w = 8 ∧ z = 1 ∧ q = 0 ∧ g = 71 ∧ d + s ≤ 8 := by
  have hMoves : k = 0 ∨ k = 1 := by omega
  rcases hMoves with rfl | rfl
  · simp at hRaw hMarked
    have hSix : w = 6 := by omega
    omega
  · simp at hRaw hMarked
    have hOne : z = 1 := by omega
    have hNone : q = 0 := by omega
    exact ⟨rfl, by omega, hOne, hNone, by omega, by omega⟩

end Erdos151.Order67
