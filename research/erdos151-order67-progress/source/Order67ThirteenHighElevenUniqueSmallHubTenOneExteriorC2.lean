import Order67ThirteenHighElevenUniqueSmallHubTenOneExteriorProfile
/-! The one-exterior equality profile overfills an omitted high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_ten_one_exterior_c2
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hpJ : p ∉ J)
    (hOne : (J ∩ (H \ insert p (H.filter (Bare G p)))).card = 1) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let U := J ∩ S
  let O := W \ J
  obtain ⟨_,hU3,hGrades,hNoOther⟩ :=
    rank_eleven_unique_small_hub_leaf_ten_one_exterior_profile
      c hH hAlpha hpH hp11 (by omega) hUnique hvH hvp hJ hJ10 hWidth hLow hpJ hOne
  change U.card = 3 at hU3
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
  have hO2 : O.card = 2 := by
    change (W \ J).card = 2
    have hh := card_sdiff_add_card_inter W J
    have heq : (W ∩ J).card = 1 := by simpa [inter_comm] using hOne
    omega
  have hpO : p ∉ O := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_insert_self _ _)
  have hOSubH : O ⊆ H := fun x hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have hIndS : G.IsIndepSet S := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) p
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have hAll (x : Fin 67) (hxU : x ∈ U) : O ⊆ H.filter (Bare G x) := by
    have hxJ := (mem_inter.mp hxU).1
    have hxS := (mem_inter.mp hxU).2
    have hxH := (mem_filter.mp hxS).1
    have hx9 := hGrades x hxU
    have hxNot7 : spokes G H x ≠ 7 := fun he =>
      rank_eleven_unique_small_hub_no_old_A c hH hAlpha hpH hp11 (by omega) hUnique hxS hx9 he
    have hZero := rank_eleven_no_eight_spokes c hH hAlpha
    have hCap := c.spokesCap x hxH
    have hn8 : spokes G H x ≠ 8 := by
      intro he
      have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,he⟩⟩
      omega
    have hHigh : 3 ≤ (H.filter (Bare G x)).card := by
      obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
      rw [hrow] at hcut
      change (H.filter (Bare G x)).card + spokes G H x = bareDegree G x at hcut
      omega
    have hBound : H.filter (Bare G x) ⊆ insert p O := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      by_cases hyp : y = p
      · exact mem_insert.mpr (Or.inl hyp)
      · have hyS : y ∉ S := fun hyS => hIndS hxS hyS hxy.1.ne hxy.1
        have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH,fun h => (mem_insert.mp h).elim hyp hyS⟩
        have hyJ : y ∉ J := fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1
        exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyW,hyJ⟩)
    have hEq : H.filter (Bare G x) = insert p O := by
      apply eq_of_subset_of_card_le hBound
      rw [card_insert_of_notMem hpO,hO2]
      exact hHigh
    intro y hy
    rw [hEq]
    exact mem_insert_of_mem hy
  obtain ⟨z,hzO⟩ := card_pos.mp (show 0 < O.card by omega)
  have hzW := (mem_sdiff.mp hzO).1
  have hzJ := (mem_sdiff.mp hzO).2
  have hzp : z ≠ p := fun he => (mem_sdiff.mp hzW).2 (he ▸ mem_insert_self _ _)
  have hvS : v ∈ S := mem_filter.mpr ⟨hvH,hvp⟩
  have hzv : z ≠ v := fun he => (mem_sdiff.mp hzW).2 (mem_insert_of_mem (he ▸ hvS))
  have hSub : U ⊆ J.filter (Bare G z) := by
    intro x hxU
    have hxJ := (mem_inter.mp hxU).1
    have hxz := (mem_filter.mp (hAll x hxU hzO)).2
    exact mem_filter.mpr ⟨hxJ,flipBare hxz⟩
  have hContacts := card_le_card hSub
  change U.card ≤ bareContacts G J z at hContacts
  have hzCap := hNoOther z hzJ hzp hzv
  omega
#print axioms rank_eleven_unique_small_hub_no_leaf_ten_one_exterior_c2
end Erdos151.Order67
