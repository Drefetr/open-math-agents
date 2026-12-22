import Order67ThirteenHighTwelveIndexedCutSelectedContacts

import Order67ThirteenHighTwelveWordCounts

/-! A bounded cut mask's pop13 is exactly the number of its core bits. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open scoped Classical

theorem pop13_small_mask_card {r v : Nat} (hr : r ≤ 13) (hv : v < 2^r) :
    pop13 v = ((univ : Finset (Fin r)).filter fun i => v.testBit i.val = true).card := by
  rw [pop13_correct,bitCount_eq_card]
  symm
  apply card_bij (fun i _ => (⟨i.val,lt_of_lt_of_le i.isLt hr⟩ : Fin 13))
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i hi j hj he
    exact Fin.ext (congrArg (fun x : Fin 13 => x.val) he)
  · intro z hz
    have hzBit := (mem_filter.mp hz).2
    have hzR : z.val < r := by
      by_contra hn
      have hzr : r ≤ z.val := by omega
      have hpow : 2^r ≤ 2^z.val := Nat.pow_le_pow_right (by decide : 0 < 2) hzr
      have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hpow)
      rw [hf] at hzBit
      contradiction
    refine ⟨⟨z.val,hzR⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact hzBit
    · exact Fin.ext rfl

theorem indexed_cut_row_pop13 {r w : Nat} (hw : r+w=13) (B : SimpleGraph (Fin r))
    (m : Fin w → Nat) (hb : ∀ j, m j < 2^r) (j : Fin w) :
    pop13 (m j) = contacts (indexedCut hw B m) univ (insideLabel hw j) := by
  rw [pop13_small_mask_card (by omega : r ≤ 13) (hb j), indexed_cut_selected_contacts]

#print axioms pop13_small_mask_card
#print axioms indexed_cut_row_pop13
end Erdos151.Order67.RankTwelveSupport
