import Order67ThirteenHighTwelveTwoCoreContactMasks

import Order67ThirteenHighTwelveRowMultiplicityCard

/-! The original cut's leaf and exceptional bounds constrain row multiplicities. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical
open MaximumCutTerra (rowMultiplicity rowMultiplicity_eq_card_filter)

theorem selected_label_filter_card {r w : Nat} (hw : r+w=13) (P : Fin 13 → Prop)
    [DecidablePred P] :
    (((univ : Finset (Fin w)).image (insideLabel hw)).filter P).card =
      ((univ : Finset (Fin w)).filter fun j => P (insideLabel hw j)).card := by
  have hinj : Function.Injective (insideLabel hw) := by
    intro i j h
    apply Sum.inr.inj
    exact (cutIndex hw).injective h
  rw [filter_image, card_image_of_injective _ hinj]

theorem two_core_leaf_special_count_bounds (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (hb : ∀ j, m j < 4) (cap : Fin 13 → Nat)
    (hLeaf : 4 ≤ (((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13))).filter
      (fun i => contacts (indexedCut (by decide : 2+11=13) B m) univ i = 1 ∧ 8 ≤ cap i)).card)
    (hSpecial : (((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13))).filter
      (fun i => 2 ≤ contacts (indexedCut (by decide : 2+11=13) B m) univ i)).card ≤ 2) :
    4 ≤ rowMultiplicity m 1 + rowMultiplicity m 2 ∧ rowMultiplicity m 3 ≤ 2 := by
  let hw : 2+11=13 := by decide
  let F := indexedCut hw B m
  let lab := insideLabel hw
  have hL0 : 4 ≤ (((univ : Finset (Fin 11)).image lab).filter
      (fun i => contacts F univ i = 1)).card := by
    have hh := card_le_card (show (((univ : Finset (Fin 11)).image lab).filter
        (fun i => contacts F univ i = 1 ∧ 8 ≤ cap i)) ⊆
        (((univ : Finset (Fin 11)).image lab).filter (fun i => contacts F univ i = 1)) from by
          intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩)
    exact hLeaf.trans hh
  rw [selected_label_filter_card] at hL0 hSpecial
  have hLeafSet : ((univ : Finset (Fin 11)).filter fun j => contacts F univ (lab j) = 1) =
      ((univ : Finset (Fin 11)).filter fun j => m j = 1) ∪
      ((univ : Finset (Fin 11)).filter fun j => m j = 2) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_union]
    exact two_core_selected_leaf_iff B m j (hb j)
  have hDis : Disjoint ((univ : Finset (Fin 11)).filter fun j => m j = 1)
      ((univ : Finset (Fin 11)).filter fun j => m j = 2) := by
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    have hh1 := (mem_filter.mp h1).2
    have hh2 := (mem_filter.mp h2).2
    omega
  rw [hLeafSet,card_union_of_disjoint hDis,← rowMultiplicity_eq_card_filter,
    ← rowMultiplicity_eq_card_filter] at hL0
  have hSpecSet : ((univ : Finset (Fin 11)).filter fun j => 2 ≤ contacts F univ (lab j)) =
      ((univ : Finset (Fin 11)).filter fun j => m j = 3) := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact two_core_selected_special_iff B m j (hb j)
  rw [hSpecSet,← rowMultiplicity_eq_card_filter] at hSpecial
  exact ⟨hL0,hSpecial⟩

#print axioms selected_label_filter_card
#print axioms two_core_leaf_special_count_bounds
end Erdos151.Order67.RankTwelveSupport
