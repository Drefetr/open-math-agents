import Order67ThirteenHighElevenUniqueSmallHubTenTwoExteriorC1
/-! A selected exterior pair excludes a ten-six member. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_two_spoke_exterior_pair_no_D
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hqW : q ∈ H \ insert p (H.filter (Bare G p))) (hrW : r ∈ H \ insert p (H.filter (Bare G p)))
    (hqr : q ≠ r) (hNotAdj : ¬ G.Adj q r) (hq10 : bareDegree G q = 10) :
    spokes G H q ≠ 6 := by
  intro hq6
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let R := (W.erase q).erase r
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hqH := (mem_sdiff.mp hqW).1
  have hqp : q ≠ p := fun he => (mem_sdiff.mp hqW).2 (he ▸ mem_insert_self _ _)
  have hNotP : ¬ Bare G q p := by
    intro h
    exact (mem_sdiff.mp hqW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hqH,flipBare h⟩))
  have hW3 : W.card = 3 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hrErase : r ∈ W.erase q := mem_erase.mpr ⟨hqr.symm,hrW⟩
  have hR1 : R.card = 1 := by
    dsimp [R]
    rw [card_erase_of_mem hrErase,card_erase_of_mem hqW,hW3]
  have hBound : H.filter (Bare G q) ⊆ S.filter (Bare G q) ∪ R := by
    intro x hx
    obtain ⟨hxH,hqx⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hqx⟩)
    · have hxp : x ≠ p := fun he => hNotP (he ▸ hqx)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      have hxq : x ≠ q := hqx.1.ne.symm
      have hxr : x ≠ r := fun he => hNotAdj (he ▸ hqx.1)
      exact mem_union_right _ (mem_erase.mpr ⟨hxr,mem_erase.mpr ⟨hxq,hxW⟩⟩)
  have hContacts : 3 ≤ (S.filter (Bare G q)).card := by
    have hh := (card_le_card hBound).trans (card_union_le _ _)
    obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) q
    rw [hRow] at hCut
    change (H.filter (Bare G q)).card + spokes G H q = bareDegree G q at hCut
    omega
  obtain ⟨J,hJ,hqJ,_,_,_,hTypes,hKeep,hCross⟩ :=
    rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
      c hH hAlpha hZero p hUnique hNotP hqH hq10 hq6
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  rw [hEmpty,sdiff_empty] at hTypes
  have hpJ : p ∉ J := by
    intro hpJ
    rcases hTypes p (mem_inter.mpr ⟨hpJ,hpH⟩) with ht | ht <;> omega
  have hpSpace : p ∈ ((H \ isolates G H) \ J).erase q := by
    simp [hEmpty,hpH,hpJ,hqp.symm]
  have hAtP := hCross p hpSpace
  rw [hEmpty,sdiff_empty] at hAtP
  have hSubset : S.filter (Bare G q) ⊆ (J ∩ H).filter (Bare G p) := by
    intro x hx
    obtain ⟨hxS,hqx⟩ := mem_filter.mp hx
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hxS
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep (mem_filter.mpr ⟨hxH,hqx⟩),hxH⟩,hpx⟩
  have hh := card_le_card hSubset
  change _ ≤ bareContacts G (J ∩ H) p at hh
  omega
#print axioms rank_eleven_unique_small_hub_two_spoke_exterior_pair_no_D
end Erdos151.Order67
