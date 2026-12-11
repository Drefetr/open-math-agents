import Order67ThirteenHighElevenUniqueSmallHubExteriorGradeCaps
/-! Selecting the whole exterior lowers each selected old spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_selected_exterior_old_grade_le_eight
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hJ : G.IsIndepSet J)
    (hWJ : H \ insert p (H.filter (Bare G p)) ⊆ J) :
    ∀ s ∈ J ∩ H.filter (Bare G p), bareDegree G s ≤ 8 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hIndS : G.IsIndepSet S := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) p
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  intro s hs
  have hsJ := (mem_inter.mp hs).1
  have hsS := (mem_inter.mp hs).2
  have hsH := (mem_filter.mp hsS).1
  have hSub : H.filter (Bare G s) ⊆ {p} := by
    intro x hx
    obtain ⟨hxH,hsx⟩ := mem_filter.mp hx
    by_cases hxp : x = p
    · simpa [hxp]
    · have hxS : x ∉ S := fun hxS => hIndS hsS hxS hsx.1.ne hsx.1
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      have hxJ := hWJ hxW
      exact (hJ hsJ hxJ hsx.1.ne hsx.1).elim
  have hCount := card_le_card hSub
  simp only [card_singleton] at hCount
  obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) s
  rw [hrow] at hcut
  change (H.filter (Bare G s)).card + spokes G H s = bareDegree G s at hcut
  have hSp := c.spokesCap s hsH
  have hn8 : spokes G H s ≠ 8 := by
    intro he
    have hp : 0 < (isolates G H).card := card_pos.mpr ⟨s,mem_filter.mpr ⟨hsH,he⟩⟩
    omega
  omega
open Classical in
theorem rank_eleven_unique_small_hub_no_eleven_p_and_full_exterior
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11) (hpJ : p ∈ J)
    (hWJ : H \ insert p (H.filter (Bare G p)) ⊆ J) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let U := T.erase p
  have hWind : G.IsIndepSet W := by
    intro x hx y hy
    exact hJ (hWJ hx) (hWJ hy)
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
  have hUle : U.card ≤ 3 := (card_le_card hUsub).trans_eq hW3
  have hUC : ∀ x ∈ U, bareDegree G x ≤ 9 := by
    intro x hx
    exact (rank_eleven_unique_small_hub_independent_exterior_grade_caps
      c hH hAlpha hpH hp11 hp2 hUnique hWind x (hUsub hx)).1
  have hUSum : (∑ x ∈ U, bareDegree G x) ≤ 9 * U.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := U) hUC
  have hHigh := sum_erase_add (s := T) (f := bareDegree G) hpT
  change (∑ x ∈ U, bareDegree G x) + bareDegree G p = (∑ x ∈ T, bareDegree G x) at hHigh
  rw [hp11] at hHigh
  have hUCard : U.card + 1 = T.card := by
    dsimp [U]; rw [card_erase_of_mem hpT]
    have := card_pos.mpr ⟨p,hpT⟩
    omega
  have hLow : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  rw [hJ11] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 73 := by omega
  have hEff : 74 ≤ ElevenHighThirteen.effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = ElevenHighThirteen.effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  omega
#print axioms rank_eleven_unique_small_hub_no_eleven_p_and_full_exterior
#print axioms rank_eleven_unique_small_hub_selected_exterior_old_grade_le_eight
end Erdos151.Order67
