import Order67ThirteenHighElevenUniqueSmallHubMarkedTwoExterior
/-! An old selected high misses all selected exterior highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_one_unselected_exterior_old_grade
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hJ : G.IsIndepSet J)
    (hWLost : ((H \ insert p (H.filter (Bare G p))) \ J).card ≤ 1) :
    ∀ x ∈ J ∩ H.filter (Bare G p), bareDegree G x ≤ 8 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let U := J ∩ S
  change (W \ J).card ≤ 1 at hWLost
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hUsub : U ⊆ J ∩ S := subset_refl _
  have hIndS : G.IsIndepSet S := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) p
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  intro x hx
  have hxU : x ∈ U := hx
  have hUC : ∀ x ∈ U, bareDegree G x ≤ 8 := by
    intro x hx
    have hxJS := hUsub hx
    have hxJ := (mem_inter.mp hxJS).1
    have hxS := (mem_inter.mp hxJS).2
    have hxH := (mem_filter.mp hxS).1
    have hxp := (mem_filter.mp hxS).2.1.ne.symm
    have hSub : H.filter (Bare G x) ⊆ insert p (W \ J) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      by_cases hyp : y = p
      · exact mem_insert.mpr (Or.inl hyp)
      · have hyS : y ∉ S := fun hyS => hIndS hxS hyS hxy.1.ne hxy.1
        have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH,fun h => (mem_insert.mp h).elim hyp hyS⟩
        have hyJ : y ∉ J := fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1
        exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyW,hyJ⟩)
    have hCount := (card_le_card hSub).trans (card_insert_le _ _)
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    change (H.filter (Bare G x)).card + spokes G H x = bareDegree G x at hcut
    have hc := c.spokesCap x hxH
    have hn8 : spokes G H x ≠ 8 := by
      intro he
      have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,he⟩⟩
      omega
    have hMax := hUnique x hxH hxp
    have hn10 := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 hp2 hUnique hxS
    have hnA : bareDegree G x = 9 → spokes G H x ≠ 7 := fun hb hc =>
      rank_eleven_unique_small_hub_no_old_A c hH hAlpha hpH hp11 hp2 hUnique hxS hb hc
    omega

  exact hUC x hxU
#print axioms rank_eleven_unique_small_hub_one_unselected_exterior_old_grade
end Erdos151.Order67
