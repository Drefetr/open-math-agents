import Order67ThirteenHighTenMAtMostTwoNoSelected

/-! Raw degree profiles of the five-high support of a `(9,6)` successor. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_six_spoke_successor_degree_profile
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {K : Finset (Fin 67)} (hWidth : (K ∩ H).card = 5)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x) :
    (∀ x ∈ K ∩ H, bareDegree G x = 9) ∨
      ∃ z ∈ K ∩ H, bareDegree G z = 8 ∧
        (∀ x ∈ K ∩ H, x ≠ z → bareDegree G x = 9) := by
  classical
  let T := K ∩ H
  have hPoint : ∀ x ∈ T, bareDegree G x ≤ 9 := by
    intro x hx
    exact hB x (mem_inter.mp hx).2
  have hTcard : T.card = 5 := by simpa [T] using hWidth
  by_cases hAll : ∀ x ∈ T, bareDegree G x = 9
  · exact Or.inl (by simpa [T] using hAll)
  · have hLow : ∃ z ∈ T, bareDegree G z ≠ 9 := by
      by_contra hn
      push_neg at hn
      exact hAll hn
    obtain ⟨z, hz, hzbNot⟩ := hLow
    have hSumT : 44 ≤ ∑ x ∈ T, bareDegree G x := by simpa [T] using hSum
    have hzb8 : bareDegree G z = 8 := by
      have hsplit := Finset.sum_erase_add T (bareDegree G) hz
      have hsumRest : ∑ x ∈ T.erase z, bareDegree G x ≤ 36 := by
        calc
          _ ≤ ∑ x ∈ T.erase z, (9 : ℕ) := Finset.sum_le_sum fun x hx => hPoint x (mem_of_mem_erase hx)
          _ = 36 := by simp [hTcard, hz]
      rw [← hsplit] at hSumT
      have hzb := hPoint z hz
      omega
    have hRestCap : ∑ x ∈ T.erase z, bareDegree G x ≤ 36 := by
      calc
        _ ≤ ∑ x ∈ T.erase z, (9 : ℕ) := Finset.sum_le_sum fun x hx => hPoint x (mem_of_mem_erase hx)
        _ = 36 := by simp [hTcard, hz]
    have hRestSum : 36 ≤ ∑ x ∈ T.erase z, bareDegree G x := by
      have hsplit := Finset.sum_erase_add T (bareDegree G) hz
      rw [← hsplit, hzb8] at hSumT
      omega
    have hOther : ∀ x ∈ T, x ≠ z → bareDegree G x = 9 := by
      intro x hx hxz
      have hxErase : x ∈ T.erase z := mem_erase.mpr ⟨hxz, hx⟩
      have hsplit := Finset.sum_erase_add (T.erase z) (bareDegree G) hxErase
      have hTail : ∑ y ∈ (T.erase z).erase x, bareDegree G y ≤ 27 := by
        calc
          _ ≤ ∑ y ∈ (T.erase z).erase x, (9 : ℕ) := Finset.sum_le_sum fun y hy => hPoint y (mem_of_mem_erase (mem_of_mem_erase hy))
          _ = 27 := by simp [hTcard, hz, hxErase]
      rw [← hsplit] at hRestCap
      have hxB := hPoint x hx
      omega
    exact Or.inr ⟨z, by simpa [T] using hz, hzb8, by simpa [T] using hOther⟩

#print axioms thirteen_ten_six_spoke_successor_degree_profile

end

end Erdos151.Order67.ElevenHighThirteen