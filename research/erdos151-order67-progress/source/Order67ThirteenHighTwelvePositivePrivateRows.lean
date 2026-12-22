import Order67ThirteenHighTwelvePositiveProbeLows
import Order67ThirteenHighTwelveRegularRootPrivateLowFiber

/-! Charge each nonprivate retained low to an omitted high and account for its free slots once. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open RankElevenLowIncidence (retained)
open RankTwelveCrossing (flipBare)
open AfterIsolation (highBarePrivateFiber)
open scoped Classical

theorem retained_private_cost {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (i : Fin 67) :
    let R := retained G H J i
    let U := (H \ J).erase i
    let d := bareContacts G (J ∩ H)
    R.card ≤ (highBarePrivateFiber G H i).card + (∑ j ∈ U, (2-d j)) +
      (∑ j ∈ U, (bareContacts G R j - (2-d j))) := by
  intro R U d
  let Bad := R.filter fun l => ∃ j ∈ U, Bare G l j
  have hN : Bad.card ≤ ∑ j ∈ U, bareContacts G R j := by
    have hpos (l : Fin 67) (_ : l ∈ R) :
        (if ∃ j ∈ U, Bare G l j then 1 else 0) ≤ bareContacts G U l := by
      split
      next h =>
        obtain ⟨j,hj,he⟩ := h
        exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,he⟩⟩
      next => exact Nat.zero_le _
    have h := sum_le_sum hpos
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at h
    exact h
  have hPriv : R \ Bad ⊆ highBarePrivateFiber G H i := by
    intro l hl
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hl
    obtain ⟨hlJH,hiBare⟩ := mem_filter.mp hR
    obtain ⟨hlJ,hlH⟩ := mem_sdiff.mp hlJH
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hlH⟩,hiBare,?_⟩
    intro j hj hBare
    by_contra hne
    by_cases hIn : j ∈ J
    · exact hJ hIn hlJ hBare.1.ne hBare.1
    · exact hn (mem_filter.mpr ⟨hR,j,mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hj,hIn⟩⟩,flipBare hBare⟩)
  have hGood := card_le_card hPriv
  have hSplit := card_sdiff_add_card_inter R Bad
  rw [inter_eq_right.mpr (show Bad ⊆ R from filter_subset _ _)] at hSplit
  have hPay := sum_le_sum (s := U) (fun j _ =>
    show bareContacts G R j ≤ (2-d j) + (bareContacts G R j-(2-d j)) by omega)
  rw [sum_add_distrib] at hPay
  omega

#print axioms retained_private_cost
end Erdos151.Order67.RankTwelveMask
