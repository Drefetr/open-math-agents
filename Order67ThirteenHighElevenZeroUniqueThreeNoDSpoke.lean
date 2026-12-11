import Order67ThirteenHighElevenZeroUniqueFourLocalRow
import Order67ThirteenHighElevenZeroUniqueFourRowProfile

/-! The three-spoke hub's old high row has no ten-six spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_no_D_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hsS : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10) :
    spokes G H s ≠ 6 := by
  intro hs6
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let A := bareRow G s
  let U := (A ∩ H).erase p
  obtain ⟨hsH,hps⟩ := mem_filter.mp hsS
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨x,hxs,hxp⟩ => hps.2 ⟨x,hxp,hxs⟩⟩
  have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ _,hsp⟩
  have hpAH := mem_inter.mpr ⟨hpA,hpH⟩
  have hSupport : A ∩ H = insert p U := (insert_erase hpAH).symm
  have hU3 : U.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) s).1
    change (A ∩ H).card + spokes G H s = bareDegree G s at h
    change ((A ∩ H).erase p).card = 3
    rw [card_erase_of_mem hpAH]
    omega
  have hSub : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    obtain ⟨h,hRow⟩ := bare_row_cut (G := G) (H := H) p
    rw [hRow] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hW4 : W.card = 4 := by
    change (H \ insert p S).card = 4
    rw [card_sdiff_of_subset hSub,card_insert_of_notMem hpS,hS8,hH]
  have hUsub : U ⊆ W := by
    intro x hx
    obtain ⟨hxne,hxAH⟩ := mem_erase.mp hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hxAH
    refine mem_sdiff.mpr ⟨hxH,?_⟩
    intro hxIn
    rcases mem_insert.mp hxIn with hEq | hxS
    · exact hxne hEq
    · have hInd := TwelveHighUpper.bare_row_independent (G := G) p
      have hxRow : x ∈ bareRow G p := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hxS).2⟩
      have hsRow : s ∈ bareRow G p := mem_filter.mpr ⟨mem_univ _,hps⟩
      have hsx := (mem_filter.mp hxA).2
      exact hInd hsRow hxRow hsx.1.ne hsx.1
  have hpU : p ∉ U := notMem_erase _ _
  have hLocal : OrdinaryLocal G A := by
    by_contra hNonlocal
    obtain ⟨J,hJ,hStep⟩ :=
      exists_ordinary_enlargement_step (TwelveHighUpper.bare_row_independent s) hNonlocal
    have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
    obtain ⟨_,_,_,hKeep,_,hCap,_,_,_⟩ :=
      rank_eleven_zero_eights_ten_six_successor_profile c hH hAlpha hZero hsH hs10 hs6 hJ hChain
    have hpJ := hKeep (mem_filter.mpr ⟨hpH,hsp⟩)
    have := hCap p (mem_inter.mpr ⟨hpJ,hpH⟩)
    omega
  obtain ⟨_,hTwo⟩ := rank_eleven_zero_unique_low_spoke_local_row_has_two_D
    c hH hAlpha hZero hpH hsH hp11 (by omega) hs10 hs6 hUnique rfl hLocal hSupport hpU hU3
  obtain ⟨w,hw⟩ := card_pos.mp (by omega :
    0 < (U.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card)
  obtain ⟨hwU,hw10,hw6⟩ := mem_filter.mp hw
  have hwW := hUsub hwU
  have hwH := (mem_sdiff.mp hwW).1
  have hwp : w ≠ p := fun h => (mem_sdiff.mp hwW).2 (h ▸ mem_insert_self _ _)
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hRev : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hwW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hRev⟩))
  have hUind : G.IsIndepSet U := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) s
      (mem_inter.mp (mem_of_mem_erase hx)).1 (mem_inter.mp (mem_of_mem_erase hy)).1
  have hRest : (W \ U).card = 1 := by rw [card_sdiff_of_subset hUsub,hW4,hU3]
  have hBound : H.filter (Bare G w) ⊆ S.filter (Bare G w) ∪ (W \ U) := by
    intro x hx
    obtain ⟨hxH,hwx⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hwx⟩)
    · have hxp : x ≠ p := fun he => hNotP (he ▸ hwx)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      exact mem_union_right _ (mem_sdiff.mpr ⟨hxW,fun hxU => hUind hwU hxU hwx.1.ne hwx.1⟩)
  have hContacts : 3 ≤ (S.filter (Bare G w)).card := by
    have h := (card_le_card hBound).trans (card_union_le _ _)
    obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) w
    rw [hRow] at hCut
    change (H.filter (Bare G w)).card + spokes G H w = bareDegree G w at hCut
    omega
  obtain ⟨J,hJ,hwJ,_,_,_,hTypes,hKeep,hCross⟩ :=
    rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
      c hH hAlpha hZero p hUnique hNotP hwH hw10 hw6
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  rw [hEmpty,sdiff_empty] at hTypes
  have hpJ : p ∉ J := by
    intro h
    rcases hTypes p (mem_inter.mpr ⟨h,hpH⟩) with ht | ht <;> omega
  have hpSpace : p ∈ ((H \ isolates G H) \ J).erase w := by
    simp [hEmpty,hpH,hpJ,hwp.symm]
  have hAtP := hCross p hpSpace
  rw [hEmpty,sdiff_empty] at hAtP
  have hSubset : S.filter (Bare G w) ⊆ (J ∩ H).filter (Bare G p) := by
    intro x hx
    obtain ⟨hxS,hwx⟩ := mem_filter.mp hx
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hxS
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep (mem_filter.mpr ⟨hxH,hwx⟩),hxH⟩,hpx⟩
  have h := card_le_card hSubset
  change _ ≤ bareContacts G (J ∩ H) p at h
  omega

#print axioms rank_eleven_zero_unique_three_no_D_spoke
end Erdos151.Order67
