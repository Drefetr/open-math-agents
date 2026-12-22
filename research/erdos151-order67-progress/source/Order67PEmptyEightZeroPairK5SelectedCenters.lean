import Order67PEmptyEightZeroPairK5Pairing

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset

/-- In a tight K5 row, two selected nonhub centers exhaust all selected vertices outside U. -/
theorem zero_pair_k5_selected_centers_exhaust_nonhub_part
    {J H U : Finset (Fin 67)} {P Q : Fin 67}
    (hUH : U ⊆ H)
    (hUCount : (J ∩ U).card = 5)
    (hHCount : (J ∩ H).card = 7)
    (hP : P ∈ J ∩ H) (hQ : Q ∈ J ∩ H)
    (hPout : P ∉ U) (hQout : Q ∉ U) (hPQ : P ≠ Q) :
    J ∩ H ⊆ U ∪ {P, Q} := by
  have hIntersect : (J ∩ H) ∩ U = J ∩ U := by
    ext z
    simp only [mem_inter]
    constructor
    · rintro ⟨⟨hzJ, hzH⟩, hzU⟩
      exact ⟨hzJ, hzU⟩
    · rintro ⟨hzJ, hzU⟩
      exact ⟨⟨hzJ, hUH hzU⟩, hzU⟩
  have hOutsideCard : ((J ∩ H) \ U).card = 2 := by
    have hs := card_sdiff_add_card_inter (J ∩ H) U
    rw [hIntersect, hHCount, hUCount] at hs
    omega
  have hPairSub : ({P, Q} : Finset (Fin 67)) ⊆ (J ∩ H) \ U := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_sdiff.mpr ⟨hP, hPout⟩
    · exact mem_sdiff.mpr ⟨hQ, hQout⟩
  have hPairCard : ({P, Q} : Finset (Fin 67)).card = 2 := by simp [hPQ]
  have hReverse : (J ∩ H) \ U ⊆ {P, Q} := by
    intro z hz
    by_contra hzPQ
    have hInsert : insert z {P, Q} ⊆ (J ∩ H) \ U := by
      intro y hy
      simp only [mem_insert, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hz
      · exact hPairSub (by simp)
      · exact hPairSub (by simp)
    have hThree : (insert z {P, Q} : Finset (Fin 67)).card = 3 := by
      simp [hzPQ, hPQ]
    have hle := card_le_card hInsert
    rw [hThree, hOutsideCard] at hle
    omega
  have hEq : (J ∩ H) \ U = {P, Q} := subset_antisymm hReverse hPairSub
  intro z hz
  by_cases hzU : z ∈ U
  · exact mem_union.mpr (Or.inl hzU)
  · have hzOut : z ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨hz, hzU⟩
    rw [hEq] at hzOut
    exact mem_union.mpr (Or.inr hzOut)

#print axioms zero_pair_k5_selected_centers_exhaust_nonhub_part

end Erdos151.Order67.ThirteenHighThirteen
