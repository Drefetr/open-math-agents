import Order67ThirteenHighElevenZeroUniqueThreeNoDSpoke

/-! A grade-ten old spoke at a three-spoke hub sees the entire exterior. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_old_ten_full_exterior
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hs : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10) :
    let W := H \ insert p (H.filter (Bare G p))
    spokes G H s = 5 ∧ W ⊆ bareRow G s ∧ G.IsIndepSet W := by
  intro W
  let S := H.filter (Bare G p)
  obtain ⟨hsH,hps⟩ := mem_filter.mp hs
  have hNot6 := rank_eleven_zero_unique_three_no_D_spoke
    c hH hAlpha hZero hpH hp11 hp3 hUnique hs hs10
  have hCap := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hsH
  have hS8 : S.card = 8 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hW4 : W.card = 4 := by
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hpSH : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 4
    rw [card_sdiff_of_subset hpSH,card_insert_of_notMem hpS,hS8,hH]
  have hIndS : G.IsIndepSet S := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) p
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have hSub : H.filter (Bare G s) ⊆ insert p (W.filter (Bare G s)) := by
    intro x hx
    obtain ⟨hxH,hsx⟩ := mem_filter.mp hx
    by_cases hxp : x = p
    · exact mem_insert.mpr (Or.inl hxp)
    · have hxS : x ∉ S := fun hx => hIndS hs hx hsx.1.ne hsx.1
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hxW,hsx⟩)
  have hHighBound := (card_le_card hSub).trans (card_insert_le _ _)
  have hWbound := card_le_card (filter_subset (Bare G s) W)
  obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) s
  rw [hRow] at hCut
  change (H.filter (Bare G s)).card + spokes G H s = bareDegree G s at hCut
  have hs5 : spokes G H s = 5 := by omega
  have hWfull : W.filter (Bare G s) = W :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hWB : W ⊆ bareRow G s := by
    intro x hx
    have hxF : x ∈ W.filter (Bare G s) := hWfull.symm ▸ hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hxF).2⟩
  exact ⟨hs5,hWB,fun x hx y hy => TwelveHighUpper.bare_row_independent (G := G) s (hWB hx) (hWB hy)⟩

#print axioms rank_eleven_zero_unique_three_old_ten_full_exterior
end Erdos151.Order67
