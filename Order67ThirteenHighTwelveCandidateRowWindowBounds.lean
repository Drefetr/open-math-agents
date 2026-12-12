import Order67ThirteenHighTwelveSmallMaskPopcount

import Order67ThirteenHighTwelveRowFlagCount

import Order67ThirteenHighTwelveTwoCoreLeafSpecialPruning

import Order67ThirteenHighTwelveTwoCoreColumns

import Order67ThirteenHighTwelveInitialWindowWeightedShortage

import Order67ThirteenHighTwelveCutEnumeration

/-! Transfer the actual cut window to row-list leaf and weighted-shortage bounds. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open MaximumCutTerra (row_flag_count_eq_card)
open scoped Classical

theorem cut_columnCount_eq_contacts {r w : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (i : Fin r) :
    columnCount (List.ofFn m) i.val = contacts (indexedCut hw B m)
      ((univ : Finset (Fin w)).image (insideLabel hw)) (outsideCutLabel hw i) := by
  rw [columnCount,row_flag_count_eq_card,indexed_cut_core_selected_contacts]

theorem cut_columnShortage_eq_omitted {r w : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) :
    columnShortage r (List.ofFn m) =
      ∑ i ∈ (univ : Finset (Fin 13)) \ ((univ : Finset (Fin w)).image (insideLabel hw)),
        (2-contacts (indexedCut hw B m) ((univ : Finset (Fin w)).image (insideLabel hw)) i) := by
  rw [columnShortage,sumBelow_eq_fin,indexed_cut_omitted_sum]
  apply sum_congr rfl
  intro i _
  rw [cut_columnCount_eq_contacts]

theorem candidate_rows_actual_window_bounds {r w : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (hb : ∀ j, m j < 2^r)
    (cap : Fin 13 → Nat)
    (hWin : MaxWindowOn (indexedCut hw B m)
      (initialSelectedCap (indexedCut hw B m) ((univ : Finset (Fin w)).image (insideLabel hw)))
      ((univ : Finset (Fin w)).image (insideLabel hw)))
    (hLeaf : 4 ≤ (((univ : Finset (Fin w)).image (insideLabel hw)).filter
      (fun i => contacts (indexedCut hw B m) univ i = 1 ∧ 8 ≤ cap i)).card) :
    4 ≤ (List.ofFn m).countP isLeafRow ∧
      ((List.ofFn m).map rowWeight).sum + columnShortage r (List.ofFn m) ≤ 2 := by
  let F := indexedCut hw B m
  let S := (univ : Finset (Fin w)).image (insideLabel hw)
  have hLeaf0 : 4 ≤ (S.filter (fun i => contacts F univ i = 1)).card := by
    have hh := card_le_card (show (S.filter (fun i => contacts F univ i = 1 ∧ 8 ≤ cap i)) ⊆
        S.filter (fun i => contacts F univ i = 1) from by
          intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩)
    exact hLeaf.trans hh
  have hFlag : (List.ofFn m).countP isLeafRow =
      (S.filter (fun i => contacts F univ i = 1)).card := by
    rw [row_flag_count_eq_card]
    change _ = (((univ : Finset (Fin w)).image (insideLabel hw)).filter (fun i => contacts F univ i = 1)).card
    rw [selected_label_filter_card]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and,isLeafRow,beq_iff_eq]
    rw [indexed_cut_row_pop13 hw B m hb j]
  have hImageSum : (∑ i ∈ S, selectedDegreeWeight (contacts F univ i)) =
      ∑ j : Fin w, selectedDegreeWeight (contacts F univ (insideLabel hw j)) := by
    change (∑ i ∈ (univ : Finset (Fin w)).image (insideLabel hw), selectedDegreeWeight (contacts F univ i)) = _
    rw [sum_image]
    intro i _ j _ heq
    apply Sum.inr.inj
    exact (cutIndex hw).injective heq
  have hRows : ((List.ofFn m).map rowWeight).sum =
      ∑ j : Fin w, selectedDegreeWeight (contacts F univ (insideLabel hw j)) := by
    rw [List.map_ofFn,List.sum_ofFn]
    apply sum_congr rfl
    intro j _
    simp [rowWeight,selectedDegreeWeight,indexed_cut_row_pop13 hw B m hb j,F]
  have hWeight := initial_window_weighted_shortage F S hWin
  rw [hImageSum, ← hRows, ← cut_columnShortage_eq_omitted hw B m] at hWeight
  exact ⟨by omega,hWeight⟩

#print axioms cut_columnCount_eq_contacts
#print axioms cut_columnShortage_eq_omitted
#print axioms candidate_rows_actual_window_bounds
end Erdos151.Order67.RankTwelveSupport
