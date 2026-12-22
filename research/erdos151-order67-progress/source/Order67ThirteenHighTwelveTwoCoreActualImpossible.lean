import Order67ThirteenHighTwelveTwoCoreValidFromWindow

import Order67ThirteenHighTwelveTwoCoreBlockMask

import Order67ThirteenHighTwelveTwoCoreGraphEncoding

import Order67ThirteenHighTwelveTwoCoreChecked

/-! Every actual sorted two-core cut satisfies a checked rejected code. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open MaximumCutTerra
open scoped Classical

theorem two_core_actual_impossible (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (hm : Monotone m) (hb : ∀ j, m j < 4) :
    ¬ CutPossible (by decide : 2+11=13) B m := by
  intro hp
  have hpCopy := hp
  let hw : 2+11=13 := by decide
  let F := indexedCut hw B m
  let S := selectedCut hw
  change AtlasTriangleFree F ∧ ∃ grade : Fin 13 → Nat, _ at hp
  obtain ⟨hTri,grade,hgrade,hten,hselected,htwo,hwindow⟩ := hp
  obtain ⟨hWin,hLeaf,_,hSpecial,hCore⟩ :=
    initial_window_pruning F S grade hgrade hten hselected htwo
      (fun cap hcap => ⟨(hwindow cap hcap).1,(hwindow cap hcap).2.1⟩)
  obtain ⟨d,hd,hedge,hvalid⟩ := two_core_valid_from_window B m hb hTri hWin
    (initialSelectedCap F S) hLeaf hSpecial hCore
  obtain ⟨d0,hd0,hedge0,hB0⟩ := two_core_word_encoding B
  have hEqD : d0=d := by
    by_cases he : B.Adj 0 1
    · have h1 := hedge.mpr he
      have h2 := hedge0.mpr he
      omega
    · have h1 : d ≠ 1 := fun hh => he (hedge.mp hh)
      have h2 : d0 ≠ 1 := fun hh => he (hedge0.mp hh)
      omega
  have hB : ∀ i j : Fin 2, (row #[2*d,d] i).testBit j = true ↔ B.Adj i j := by
    simpa [hEqD] using hB0
  obtain ⟨c0,c1,c2,c3,hc,hrows⟩ := two_core_sorted_rows_covered m hm hb
  have hc1 : rowMultiplicity m 1 = c1 := by
    unfold rowMultiplicity
    rw [hrows]
    simp [twoCoreBlocks,List.count_replicate]
  have hc2 : rowMultiplicity m 2 = c2 := by
    unfold rowMultiplicity
    rw [hrows]
    simp [twoCoreBlocks,List.count_replicate]
  have hc3 : rowMultiplicity m 3 = c3 := by
    unfold rowMultiplicity
    rw [hrows]
    simp [twoCoreBlocks,List.count_replicate]
  have hCode : twoCodeAdmissible d c3 c1 c2 = true := by
    apply decide_eq_true
    change TwoCoreCodeValid d c3 c1 c2
    simpa [hc1,hc2,hc3] using hvalid
  have hM := two_core_blocks_to_code_mask m c0 c1 c2 c3 hc hrows
  exact two_core_impossible_of_valid hCode hB hM hpCopy

#print axioms two_core_actual_impossible
end Erdos151.Order67.RankTwelveSupport
