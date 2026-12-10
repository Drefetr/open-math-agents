import Mathlib.Tactic

/-! Crossing arithmetic when the selected set omits the first of two centers. -/

namespace Erdos151.Order67.ThirteenHighThirteen

theorem six_isolated_two_center_crossing_gains {s δ C : ℕ}
    (hCross : (C ≤ 4 ∧ C ≤ 2 * s) ∨
      ∃ d ≤ 5, s = d + 1 ∧ C ≤ min 2 d + min (5 - d) (2 + 2 * δ)) :
    C ≤ s + δ + 2 ∧ (3 ≤ s → C ≤ s + δ + 1) ∧ (4 ≤ s → C ≤ s + δ) := by
  rcases hCross with ⟨h4,hs⟩ | ⟨d,hd,rfl,hC⟩
  · omega
  · have hCap := hC.trans (Nat.add_le_add_left (min_le_left _ _) _)
    have hGrade := hC.trans (Nat.add_le_add_left (min_le_right _ _) _)
    interval_cases d <;> norm_num at * <;> omega

theorem six_isolated_two_center_near_omitted_false {n k s r δ C floor : ℕ}
    (hn : 9 ≤ n) (hn' : n ≤ 13) (hk : k ≤ 5)
    (ht : k + s + 16 ≤ 2 * n) (hr : 16 ≤ n + r)
    (hf : floor = if n = 9 then 52 else if n = 10 then 63 else if n = 11 then 74
      else if n = 12 then 84 else 95)
    (hBudget : floor + r + s + δ ≤ 5 * n + 3 * (k + s) + 2 + C)
    (hCross : (C ≤ 4 ∧ C ≤ 2 * s) ∨
      ∃ d ≤ 5, s = d + 1 ∧ C ≤ min 2 d + min (5 - d) (2 + 2 * δ)) : False := by
  obtain ⟨hGain,hGain3,hGain4⟩ := six_isolated_two_center_crossing_gains hCross
  interval_cases n <;> norm_num at hf hBudget ht hr
  · omega
  · omega
  · omega
  · have he : k + s = 8 := by omega
    have := hGain3 (by omega)
    omega
  · have he : 9 ≤ k + s := by omega
    have := hGain4 (by omega)
    omega

#print axioms six_isolated_two_center_crossing_gains
#print axioms six_isolated_two_center_near_omitted_false
end Erdos151.Order67.ThirteenHighThirteen
