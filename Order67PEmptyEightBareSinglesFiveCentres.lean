import Order67PEmptyEightPairedOmissions

/-! A five-hub terminal in the adjacent-single-center case selects one center of each kind. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem zero_pair_k5_bare_singles_centres
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)} {a b : Fin 67}
    (hUH : U ⊆ H) (hU : U.card = 8)
    (hOne : ∀ u ∈ U, bareContacts G H u = 1)
    (ha : a ∈ H \ U) (hb : b ∈ H \ U) (hab : Bare G a b)
    (hD : ∀ x ∈ H \ U, x ≠ a → x ≠ b → bareContacts G U x = 2)
    (hJ : G.IsIndepSet J) (ht : (J ∩ H).card = 7) (h5 : (J ∩ U).card = 5) :
    ∃ s ∈ J ∩ (H \ U), ∃ t ∈ J ∩ (H \ U),
      (s = a ∨ s = b) ∧ t ≠ a ∧ t ≠ b ∧ J ∩ (H \ U) = {s,t} := by
  let X := H \ U
  let S := J ∩ H
  let A := J ∩ X
  have hSU : S ∩ U = J ∩ U := by
    ext x
    simp only [S,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
  have hSX : S \ U = A := by ext x; simp [S,A,X,and_assoc]
  have hA : A.card = 2 := by
    have hh := card_sdiff_add_card_inter S U
    rw [hSU,hSX,h5,show S.card = 7 from ht] at hh
    omega
  have hO : (U \ J).card = 3 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J,h5,hU] at hh
    omega
  obtain ⟨x,y,hxy,hPair⟩ := card_eq_two.mp hA
  have hx : x ∈ A := hPair.symm ▸ by simp
  have hy : y ∈ A := hPair.symm ▸ by simp
  obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
  obtain ⟨hyJ,hyX⟩ := mem_inter.mp hy
  have hn : ¬ ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) := by
    rintro ⟨rfl | rfl,rfl | rfl⟩
    · exact hxy rfl
    · exact hJ hxJ hyJ hab.1.ne hab.1
    · exact hJ hyJ hxJ hab.1.ne hab.1
    · exact hxy rfl
  have hs : (x = a ∨ x = b) ∨ (y = a ∨ y = b) := by
    by_contra! h
    have hh := noP_eight_selected_centres_omission_bound hUH hOne hJ
      (A := A) inter_subset_left inter_subset_right
    rw [hPair,sum_pair hxy,hD x hxX h.1.1 h.1.2,hD y hyX h.2.1 h.2.2,hO] at hh
    omega
  rcases hs with hs | hs
  · exact ⟨x,hx,y,hy,hs,fun h => hn ⟨hs,Or.inl h⟩,fun h => hn ⟨hs,Or.inr h⟩,hPair⟩
  · exact ⟨y,hy,x,hx,hs,fun h => hn ⟨Or.inl h,hs⟩,fun h => hn ⟨Or.inr h,hs⟩,
      hPair.trans (pair_comm _ _)⟩

#print axioms zero_pair_k5_bare_singles_centres
end Erdos151.Order67.ThirteenHighThirteen
