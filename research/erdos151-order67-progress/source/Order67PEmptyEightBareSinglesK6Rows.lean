import Order67PEmptyEightOnlyZeroPair

/-! Exact rows of a six-hub terminal in the three-double, two-single topology. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_eight_zero_pair_leaf_row
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)}
    (hUH : U ⊆ H) (hOne : ∀ u ∈ U, bareContacts G H u = 1)
    (hNoPair : ∀ u ∈ U, ∀ v ∈ U, ¬ Bare G u v) {u : Fin 67} (hu : u ∈ U) :
    ∃ p ∈ H \ U, H.filter (Bare G u) = {p} ∧ Bare G u p := by
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (H.filter (Bare G u)).card = 1 from hOne u hu)
  obtain ⟨hpH,hup⟩ := mem_filter.mp (show p ∈ H.filter (Bare G u) from hp.symm ▸ mem_singleton_self _)
  exact ⟨p,mem_sdiff.mpr ⟨hpH,fun h => hNoPair u hu p h hup⟩,hp,hup⟩

open Classical in
theorem noP_eight_zero_pair_k6_rows
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (ht : (J ∩ H).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let S := J ∩ H
    (J ∩ U).card = 6 → p ∈ J ∩ X →
    J ∩ X = {p} ∧ (U \ J).card = 2 ∧
    (∑ x ∈ S, (7 - spokes G H x)) = 7 - spokes G H p ∧
    ∀ y, bareContacts G S y =
      (if Bare G y p then 1 else 0) + bareContacts G (J ∩ U) y := by
  intro U X S hk hp
  have hSU : S ∩ U = J ∩ U := by ext x; simp [S,U]
  have hSX : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
  have hJX : J ∩ X = {p} := by
    have hh := card_sdiff_add_card_inter S U
    rw [hSU,hSX,hk,show S.card = 7 from ht] at hh
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by rw [card_singleton]; omega)
  have hOmit : (U \ J).card = 2 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hk,show U.card = 8 from hCount] at hh
    omega
  refine ⟨hJX,hOmit,?_,?_⟩
  · have hz : (∑ x ∈ S ∩ U, (7 - spokes G H x)) = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [(mem_filter.mp (mem_inter.mp hx).2).2]
      decide
    have hh := sum_sdiff (f := fun x => 7 - spokes G H x) (inter_subset_left : S ∩ U ⊆ S)
    have he : S \ (S ∩ U) = S \ U := by ext x; simp
    rw [he,hSX,hJX,sum_singleton,hz,add_zero] at hh
    exact hh.symm
  · intro y
    have hh := bareContacts_partition (G := G) (I := S) (H := U) y
    rw [hSX,hJX,hSU] at hh
    rw [←hh]
    by_cases h : Bare G y p <;> simp [bareContacts,filter_singleton,h]

#print axioms noP_eight_zero_pair_leaf_row
#print axioms noP_eight_zero_pair_k6_rows
end Erdos151.Order67.ThirteenHighThirteen
