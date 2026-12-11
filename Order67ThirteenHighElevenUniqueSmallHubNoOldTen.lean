import Order67ThirteenHighElevenUniqueSmallHubNoD
/-! No grade-ten vertex lies in a unique small hub's high bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_no_old_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hs : s ∈ H.filter (Bare G p)) : bareDegree G s ≠ 10 := by
  intro hs10
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  obtain ⟨hsH,hps⟩ := mem_filter.mp hs
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hpSH : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hWcard : W.card + S.card + 1 = 13 := by
    dsimp [W]
    rw [card_sdiff_of_subset hpSH,card_insert_of_notMem hpS]
    omega
  have hWle : W.card ≤ 3 := by omega
  have hIndS : G.IsIndepSet S := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) p
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have hSub : H.filter (Bare G s) ⊆ insert p W := by
    intro x hx
    obtain ⟨hxH,hsx⟩ := mem_filter.mp hx
    by_cases hxp : x = p
    · exact mem_insert.mpr (Or.inl hxp)
    · have hxS : x ∉ S := fun hx => hIndS hs hx hsx.1.ne hsx.1
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      exact mem_insert_of_mem hxW
  have hHighBound := (card_le_card hSub).trans (card_insert_le _ _)
  obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) s
  rw [hRow] at hCut
  change (H.filter (Bare G s)).card + spokes G H s = bareDegree G s at hCut
  have hsCap := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hsH hs10
  have hs6 : spokes G H s = 6 := by omega
  exact rank_eleven_unique_small_hub_no_old_ten_six c hH hAlpha hpH hp11 hp2 hUnique hs hs10 hs6
#print axioms rank_eleven_unique_small_hub_no_old_ten
end Erdos151.Order67
