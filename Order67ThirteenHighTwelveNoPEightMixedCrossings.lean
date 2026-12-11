import Order67ThirteenHighTwelveNoPEightMixedProbe

/-! A mixed probe must deliver at least six bare crossings into omitted exterior highs. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem exterior_crossing_lower (K : EightMixedProbe G H u p)
    (hH : H.card = 13) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) :
    let X := H \ H.filter (fun x => spokes G H x = 8)
    (K.anchors ∩ X).card + (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 7 ∧
      6 ≤ ∑ y ∈ X \ K.anchors, bareContacts G (K.anchors ∩ H) y := by
  intro X
  let U := H.filter fun x => spokes G H x = 8
  let J := K.anchors
  let S := J ∩ H
  let k := (J ∩ U).card
  let Y := X \ J
  let O := (H \ J).erase u
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hU : U ⊆ H := filter_subset _ _
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset hU,show U.card = 8 from h8,hH]
  have hParts : S = (J ∩ X) ∪ (J ∩ U) := by
    ext t
    simp only [S,X,mem_union,mem_inter,mem_sdiff]
    exact ⟨fun ⟨hJ,hH⟩ => by by_cases ht : t ∈ U <;> first | exact Or.inr ⟨hJ,ht⟩ | exact Or.inl ⟨hJ,hH,ht⟩,
      fun h => h.elim (fun hh => ⟨hh.1,hh.2.1⟩) (fun hh => ⟨hh.1,hU hh.2⟩)⟩
  have hDisj : Disjoint (J ∩ X) (J ∩ U) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (mem_sdiff.mp (mem_inter.mp h₁).2).2 (mem_inter.mp h₂).2)
  have hW : S.card = 7 := K.width
  rw [hParts,card_union_of_disjoint hDisj] at hW
  refine ⟨hW,?_⟩
  have hY := card_sdiff_add_card_inter X J
  rw [inter_comm,hX5] at hY
  have hYSub : Y ⊆ O := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    exact mem_erase.mpr ⟨fun h => hyU (h.symm ▸ mem_filter.mpr ⟨huH,hu8⟩),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hShort : (∑ y ∈ Y, q y) ≤ ∑ y ∈ O, q y :=
    sum_le_sum_of_subset_of_nonneg hYSub (fun _ _ _ => Nat.zero_le _)
  have hL : (∑ _y ∈ Y, (2 : ℕ)) ≤ ∑ y ∈ Y, (bareContacts G S y + q y) := by
    apply sum_le_sum
    intro y hy
    have hyU : y ∉ U := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    simp only [q,if_neg hyU,Nat.sub_zero]
    omega
  rw [sum_const,smul_eq_mul,sum_add_distrib] at hL
  have hBudget := K.budget
  change 10 + _ + _ + (∑ y ∈ O, q y) ≤ 2 * k at hBudget
  change Y.card + (J ∩ X).card = 5 at hY
  change (J ∩ X).card + k = 7 at hW
  change 6 ≤ ∑ y ∈ Y, bareContacts G S y
  omega

#print axioms exterior_crossing_lower
end Erdos151.Order67.EightMixedProbe
