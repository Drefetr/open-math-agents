import Order67ThirteenHighElevenUniqueSmallHubMarkedNoExterior
import Order67ThirteenHighTwelveNoEightCrossingCounts
/-! A marked eleven-set cannot select the hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_eleven_p_selected
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvp : Bare G p v) (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hLow : 4 ≤ bareContacts G (J \ H) v) (hpJ : p ∈ J) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let U := T.erase p
  have hWle : W.card ≤ 3 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    have hWCard : W.card + S.card + 1 = 13 := by
      dsimp [W]
      rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
      omega
    omega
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
  rw [hJ11] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 76 := by omega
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
  have hVEx : 3 ≤ bareContacts G J v - 2 := by omega
  have hV := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  omega
#print axioms rank_eleven_unique_small_hub_no_leaf_eleven_p_selected
end Erdos151.Order67
