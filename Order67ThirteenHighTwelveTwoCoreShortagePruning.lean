import Order67ThirteenHighTwelveTwoCoreColumns

import Order67ThirteenHighTwelveTwoCoreLeafSpecialPruning

import Order67ThirteenHighTwelveInitialWindowShortage

/-! The two-core generator's coupled shortage inequality follows from the window. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical
open MaximumCutTerra (rowMultiplicity rowMultiplicity_eq_card_filter)

theorem two_core_window_shortage (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (hb : ∀ j, m j < 4)
    (hWin : MaxWindowOn (indexedCut (by decide : 2+11=13) B m)
      (initialSelectedCap (indexedCut (by decide : 2+11=13) B m)
        ((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13))))
      ((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13)))) :
    rowMultiplicity m 3 + (2-(rowMultiplicity m 3 + rowMultiplicity m 1)) +
      (2-(rowMultiplicity m 3 + rowMultiplicity m 2)) ≤ 2 := by
  let hw : 2+11=13 := by decide
  let F := indexedCut hw B m
  let S := (univ : Finset (Fin 11)).image (insideLabel hw)
  have hs := initial_window_special_shortage F S hWin
  have hspec : (S.filter (fun i => 2 ≤ contacts F univ i)).card = rowMultiplicity m 3 := by
    change (((univ : Finset (Fin 11)).image (insideLabel hw)).filter (fun i => 2 ≤ contacts F univ i)).card = _
    rw [selected_label_filter_card, rowMultiplicity_eq_card_filter]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact two_core_selected_special_iff B m j (hb j)
  have hsum := indexed_cut_omitted_sum hw (fun i => 2-contacts F S i)
  change (∑ i ∈ (univ : Finset (Fin 13)) \ S, (2-contacts F S i)) = _ at hsum
  rw [hspec,hsum] at hs
  simp only [Fin.sum_univ_two] at hs
  have hc := two_core_column_contacts B m hb
  rw [hc.1,hc.2] at hs
  omega

#print axioms two_core_window_shortage
end Erdos151.Order67.RankTwelveSupport
