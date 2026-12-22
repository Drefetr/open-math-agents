import Order67ThirteenHighElevenUniqueSmallHubTenNoExterior
import Order67ThirteenHighTwelveNoEightCrossingCounts
/-! A marked ten containing the hub must select all three exterior highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_leaf_ten_p_selected_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (J \ H) v)
    (hpJ : p ∈ J) :
    let W := H \ insert p (H.filter (Bare G p))
    spokes G H p = 2 ∧ W.card = 3 ∧ W ⊆ J ∧ G.IsIndepSet W ∧
      26 ≤ ∑ x ∈ W, bareDegree G x := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let U := T.erase p
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hpSH : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hWCard : W.card + S.card + 1 = 13 := by
    dsimp [W]
    rw [card_sdiff_of_subset hpSH,card_insert_of_notMem hpS]
    omega
  have hWle : W.card ≤ 3 := by omega
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ,hpH⟩
  have hUsub : U ⊆ W := by
    intro x hx
    have hxT := mem_of_mem_erase hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxT
    have hxp := ne_of_mem_erase hx
    have hxS : x ∉ S := by
      intro hxS
      have hpx := (mem_filter.mp hxS).2
      exact hJ hpJ hxJ hpx.1.ne hpx.1
    exact mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
  have hUle : U.card ≤ 3 := (card_le_card hUsub).trans hWle
  have hUC : ∀ x ∈ U, bareDegree G x ≤ 10 := by
    intro x hx
    exact hUnique x (mem_inter.mp (mem_of_mem_erase hx)).2 (ne_of_mem_erase hx)
  have hUSum : (∑ x ∈ U, bareDegree G x) ≤ 10 * U.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := U) hUC
  have hHigh := sum_erase_add (s := T) (f := bareDegree G) hpT
  change (∑ x ∈ U, bareDegree G x) + bareDegree G p = (∑ x ∈ T, bareDegree G x) at hHigh
  rw [hp11] at hHigh
  have hUCard : U.card + 1 = T.card := by
    dsimp [U]; rw [card_erase_of_mem hpT]
    have := card_pos.mpr ⟨p,hpT⟩
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  rw [hJ10] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 51 + 5 * T.card := by omega
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hLowSet : (J \ H).filter (Bare G v) ⊆ J.filter (Bare G v) :=
    filter_subset_filter _ sdiff_subset
  have hpContact : p ∈ J.filter (Bare G v) := mem_filter.mpr ⟨hpJ,flipBare hvp⟩
  have hpNotLow : p ∉ (J \ H).filter (Bare G v) := by
    intro h
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 hpH
  have hInsert : insert p ((J \ H).filter (Bare G v)) ⊆ J.filter (Bare G v) :=
    insert_subset hpContact hLowSet
  have hRet := card_le_card hInsert
  rw [card_insert_of_notMem hpNotLow] at hRet
  change bareContacts G (J \ H) v + 1 ≤ bareContacts G J v at hRet
  have hVEx : 4 ≤ bareContacts G J v - 2 := by omega
  have hV := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hLocal := rank_eleven_unique_small_hub_leaf_ten_local
    c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow
  have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  change T.card ≤ 4 at hWidth
  have hT4 : T.card = 4 := by omega
  have hU3 : U.card = 3 := by omega
  have hW3 : W.card = 3 := by have hh := card_le_card hUsub; omega
  have hpEq : spokes G H p = 2 := by omega
  have hUW : U = W := eq_of_subset_of_card_le hUsub (by omega)
  have hWJ : W ⊆ J := by
    intro x hx
    have hxU : x ∈ U := hUW.symm ▸ hx
    exact (mem_inter.mp (mem_of_mem_erase hxU)).1
  have hWind : G.IsIndepSet W := by
    intro x hx y hy
    exact hJ (hWJ hx) (hWJ hy)
  have hLow6 : (J \ H).card = 6 := by omega
  have hSum26 : 26 ≤ ∑ x ∈ W, bareDegree G x := by
    rw [← hUW]
    rw [hLow6] at hLowSum
    omega
  exact ⟨hpEq,hW3,hWJ,hWind,hSum26⟩
#print axioms rank_eleven_unique_small_hub_leaf_ten_p_selected_profile
end Erdos151.Order67
