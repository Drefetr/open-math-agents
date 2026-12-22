import Order67PEmptyEightMixedZeroPairProfile

/-! A k=5 terminal forces the two single centers to be a bare pair. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph

open Classical in
theorem zero_pair_k5_saturation_forces_single_centers_bare
    {G : SimpleGraph (Fin 67)} {H S U : Finset (Fin 67)}
    {A D E e a₁ a₂ : Fin 67}
    (hS : S ⊆ U ∪ {A, D})
    (hEH : E ∈ H) (heIn : e ∈ S) (heBare : Bare G E e)
    (hEone : U.filter (Bare G E) = {e})
    (hEsat : 2 ≤ bareContacts G S E)
    (hAcontacts : bareContacts G H A = 2)
    (ha₁ : a₁ ∈ H.filter (Bare G A))
    (ha₂ : a₂ ∈ H.filter (Bare G A))
    (haNe : a₁ ≠ a₂) (heNe₁ : E ≠ a₁) (heNe₂ : E ≠ a₂) :
    Bare G D E := by
  have hBareSymm {x y : Fin 67} (hxy : Bare G x y) : Bare G y x := by
    exact ⟨hxy.1.symm, by
      rintro ⟨z, hzy, hzx⟩
      exact hxy.2 ⟨z, hzx, hzy⟩⟩
  have hAENot : ¬ Bare G A E := by
    intro hAE
    have hA1 : a₁ ∈ H.filter (Bare G A) := ha₁
    have hA2 : a₂ ∈ H.filter (Bare G A) := ha₂
    have hAEH : E ∈ H.filter (Bare G A) := by
      exact mem_filter.mpr ⟨hEH, hAE⟩
    have hThree : ({a₁, a₂, E} : Finset (Fin 67)) ⊆ H.filter (Bare G A) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hA1
      · exact hA2
      · exact hAEH
    have hCard := card_le_card hThree
    have hCard3 : ({a₁, a₂, E} : Finset (Fin 67)).card = 3 := by
      simp [haNe, Ne.symm heNe₁, Ne.symm heNe₂]
    change (H.filter (Bare G A)).card = 2 at hAcontacts
    omega
  by_contra hDE
  have hContactSubset : S.filter (Bare G E) ⊆ {e} := by
    intro z hz
    obtain ⟨hzS, hzBare⟩ := mem_filter.mp hz
    have hzSD : z ∈ U ∪ {A, D} := hS hzS
    simp only [mem_union, mem_insert, mem_singleton] at hzSD
    rcases hzSD with hzU | rfl | rfl
    · have hzE : z ∈ U.filter (Bare G E) := mem_filter.mpr ⟨hzU, hzBare⟩
      rw [hEone] at hzE
      exact hzE
    · exact False.elim (hAENot (hBareSymm hzBare))
    · exact False.elim (hDE (hBareSymm hzBare))
  have hContactLe : bareContacts G S E ≤ 1 := by
    change (S.filter (Bare G E)).card ≤ 1
    exact (card_le_card hContactSubset).trans (by simp)
  have hPos : 2 ≤ bareContacts G S E := hEsat
  omega

#print axioms zero_pair_k5_saturation_forces_single_centers_bare

open Classical in
theorem zero_pair_nonbare_single_centers_excludes_k5_terminal
    {G : SimpleGraph (Fin 67)} {H S U : Finset (Fin 67)}
    {A D E e a₁ a₂ : Fin 67}
    (hDE : ¬ Bare G D E)
    (hS : S ⊆ U ∪ {A, D})
    (hEH : E ∈ H) (heIn : e ∈ S) (heBare : Bare G E e)
    (hEone : U.filter (Bare G E) = {e})
    (hEsat : 2 ≤ bareContacts G S E)
    (hAcontacts : bareContacts G H A = 2)
    (ha₁ : a₁ ∈ H.filter (Bare G A))
    (ha₂ : a₂ ∈ H.filter (Bare G A))
    (haNe : a₁ ≠ a₂) (heNe₁ : E ≠ a₁) (heNe₂ : E ≠ a₂) : False := by
  exact hDE (zero_pair_k5_saturation_forces_single_centers_bare
    hS hEH heIn heBare hEone hEsat hAcontacts ha₁ ha₂ haNe heNe₁ heNe₂)

#print axioms zero_pair_nonbare_single_centers_excludes_k5_terminal

theorem four_leaves_cannot_route_through_three_discarded_lows
    {G : SimpleGraph (Fin 67)} {L C : Finset (Fin 67)}
    (hL : L.card = 4) (hC : C.card = 3)
    (hEachLeaf : ∀ x ∈ L, 0 < bareContacts G C x)
    (hEachLow : ∀ y ∈ C, bareContacts G L y ≤ 1) : False := by
  have hLeft : 4 ≤ ∑ x ∈ L, bareContacts G C x := by
    calc
      4 = ∑ x ∈ L, (1 : ℕ) := by simp [hL]
      _ ≤ ∑ x ∈ L, bareContacts G C x := by
        apply sum_le_sum
        intro x hx
        exact Nat.succ_le_iff.mpr (hEachLeaf x hx)
  have hSwap := sum_bareContacts_comm (G := G) L C
  have hRight : (∑ y ∈ C, bareContacts G L y) ≤ 3 := by
    calc
      _ ≤ ∑ y ∈ C, (1 : ℕ) := by
        apply sum_le_sum
        intro y hy
        exact hEachLow y hy
      _ = 3 := by simp [hC]
  rw [← hSwap] at hRight
  omega

#print axioms four_leaves_cannot_route_through_three_discarded_lows

end Erdos151.Order67.ThirteenHighThirteen
