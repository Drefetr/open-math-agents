import Order67ThirteenHighElevenZeroUniqueFourExteriorTenNeighbors

/-! A grade-ten old spoke sees the four exterior highs other than the exterior ten-five. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_old_ten_exterior_row
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)} {p w s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hU : G.IsIndepSet U) (hU3 : U.card = 3)
    (hSub : U ⊆ H \ insert p (H.filter (Bare G p))) (hw : w ∈ U)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5)
    (hCol : bareContacts G (H.filter (Bare G p)) w = 3)
    (hs : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10) :
    let W := H \ insert p (H.filter (Bare G p))
    W.filter (Bare G s) = W.erase w := by
  intro W
  let S := H.filter (Bare G p)
  have hwW : w ∈ W := hSub hw
  obtain ⟨hNbr,hRest⟩ := rank_eleven_zero_unique_four_exterior_ten_neighbors
    hH hpH hp11 hp4 hU hU3 hSub hw hw10 hw5 hCol
  change W.filter (Bare G w) = W \ U at hNbr
  change (W \ U).card = 2 at hRest
  obtain ⟨hsH,hps⟩ := mem_filter.mp hs
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨x,hxs,hxp⟩ => hps.2 ⟨x,hxp,hxs⟩⟩
  have hsNot6 := rank_eleven_zero_unique_four_no_D_spoke c hH hAlpha hZero hpH hp11 hp4 hUnique hs hs10
  have hsBound := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hsH
  have hs5 : spokes G H s ≤ 5 := by omega
  have hW5 : W.card = 5 := by
    have h := card_sdiff_add_card_eq_card (show U ⊆ W from hSub)
    omega
  have hIndS : G.IsIndepSet S := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) p
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have hFilter : H.filter (Bare G s) ⊆ insert p (W.filter (Bare G s)) := by
    intro x hx
    obtain ⟨hxH,hsx⟩ := mem_filter.mp hx
    by_cases hxp : x = p
    · exact mem_insert.mpr (Or.inl hxp)
    · have hxS : x ∉ S := fun hxS => hIndS hs hxS hsx.1.ne hsx.1
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hxW,hsx⟩)
  have hFilterCount := (card_le_card hFilter).trans (card_insert_le _ _)
  have hCut := (bare_row_cut (G := G) (H := H) s).1
  rw [(bare_row_cut (G := G) (H := H) s).2] at hCut
  change (H.filter (Bare G s)).card + spokes G H s = bareDegree G s at hCut
  have hBound : 4 ≤ (W.filter (Bare G s)).card := by omega
  have hOmit : w ∉ W.filter (Bare G s) := by
    intro h
    have hsw := (mem_filter.mp h).2
    have hSubset : W.filter (Bare G s) ⊆ W \ (W \ U) := by
      intro x hx
      obtain ⟨hxW,hsx⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨hxW,?_⟩
      intro hxOut
      have hwx : Bare G w x := by
        have hmem : x ∈ W.filter (Bare G w) := hNbr.symm ▸ hxOut
        exact (mem_filter.mp hmem).2
      exact hsw.2 ⟨x,hsx.1.symm,hwx.1.symm⟩
    have hCard := card_le_card hSubset
    rw [card_sdiff_of_subset sdiff_subset,hW5,hRest] at hCard
    omega
  apply eq_of_subset_of_card_le
  · intro x hx
    exact mem_erase.mpr ⟨fun he => hOmit (he ▸ hx),(mem_filter.mp hx).1⟩
  · rw [card_erase_of_mem hwW,hW5]
    exact hBound

#print axioms rank_eleven_zero_unique_four_old_ten_exterior_row
end Erdos151.Order67
