import Order67ThirteenHighElevenUniqueSmallHubOneSpokeNoR
import Order67ThirteenHighTwelveNoEightCrossingCounts
/-! Two exterior grade-ten highs at a one-spoke hub share six six-spoke old highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_one_spoke_two_tens_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp1 : spokes G H p = 1)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hWind : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hqW : q ∈ H \ insert p (H.filter (Bare G p))) (hq10 : bareDegree G q = 10)
    (hyW : y ∈ H \ insert p (H.filter (Bare G p))) (hy10 : bareDegree G y = 10)
    (hqy : q ≠ y) :
    spokes G H q = 4 ∧ spokes G H y = 4 ∧
      (H.filter (Bare G q)).card = 6 ∧ H.filter (Bare G q) = H.filter (Bare G y) ∧
      ∀ x ∈ H.filter (Bare G q), spokes G H x ≤ 6 := by
  let D := (H.filter (Bare G p)).filter (fun x => spokes G H x ≠ 7)
  let X := H.filter (Bare G q)
  let Y := H.filter (Bare G y)
  obtain ⟨hqSub,hDcap,hq5⟩ := rank_eleven_unique_small_hub_independent_exterior_general_contacts
    c hH hAlpha hpH hp11 (by omega) hUnique hWind hqW
  obtain ⟨hySub,_,hy5⟩ := rank_eleven_unique_small_hub_independent_exterior_general_contacts
    c hH hAlpha hpH hp11 (by omega) hUnique hWind hyW
  change X ⊆ D at hqSub
  change Y ⊆ D at hySub
  change D.card + spokes G H p ≤ 7 at hDcap
  have hqNo5 : spokes G H q ≠ 5 := fun h =>
    rank_eleven_unique_small_hub_one_spoke_two_exterior_tens_no_R
      c hH hAlpha hpH hp11 hp1 hUnique hWind hqW hq10 hyW hy10 hqy h
  have hyNo5 : spokes G H y ≠ 5 := fun h =>
    rank_eleven_unique_small_hub_one_spoke_two_exterior_tens_no_R
      c hH hAlpha hpH hp11 hp1 hUnique hWind hyW hy10 hqW hq10 hqy.symm h
  have hq4 : spokes G H q ≤ 4 := by have := hq5 hq10; omega
  have hy4 : spokes G H y ≤ 4 := by have := hy5 hy10; omega
  have hX6 : 6 ≤ X.card := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) q
    rw [hrow] at hcut
    change X.card + spokes G H q = bareDegree G q at hcut
    omega
  have hY6 : 6 ≤ Y.card := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) y
    rw [hrow] at hcut
    change Y.card + spokes G H y = bareDegree G y at hcut
    omega
  have hDX := card_le_card hqSub
  have hDY := card_le_card hySub
  have hD6 : D.card = 6 := by omega
  have hXeq : X = D := eq_of_subset_of_card_le hqSub (by omega)
  have hYeq : Y = D := eq_of_subset_of_card_le hySub (by omega)
  have hqEq : spokes G H q = 4 := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) q
    rw [hrow] at hcut
    change X.card + spokes G H q = bareDegree G q at hcut
    omega
  have hyEq : spokes G H y = 4 := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) y
    rw [hrow] at hcut
    change Y.card + spokes G H y = bareDegree G y at hcut
    omega
  have hXeq6 : X.card = 6 := by omega
  refine ⟨hqEq,hyEq,hXeq6,?_,?_⟩
  · exact hXeq.trans hYeq.symm
  · intro x hx
    have hxD : x ∈ D := hXeq ▸ hx
    have hxS := (mem_filter.mp hxD).1
    have hxH := (mem_filter.mp hxS).1
    have hpx := (mem_filter.mp hxS).2
    have hqx := (mem_filter.mp hx).2
    have hyx : Bare G y x := (mem_filter.mp (hYeq.symm ▸ hxD)).2
    have h3 : 3 ≤ (H.filter (Bare G x)).card := by
      have hpne : p ≠ q := fun he => (mem_sdiff.mp hqW).2 (he.symm ▸ mem_insert_self _ _)
      have hpy : p ≠ y := fun he => (mem_sdiff.mp hyW).2 (he.symm ▸ mem_insert_self _ _)
      have hpair : ({p,q,y} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hpH,flipBare hpx⟩
        · exact mem_filter.mpr ⟨(mem_sdiff.mp hqW).1,flipBare hqx⟩
        · exact mem_filter.mpr ⟨(mem_sdiff.mp hyW).1,flipBare hyx⟩
      have hh := card_le_card hpair
      simp [hpne,hpy,hqy] at hh
      exact hh
    have hxp : x ≠ p := hpx.1.ne.symm
    have hgrade := hUnique x hxH hxp
    have hn10 := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 (by omega) hUnique hxS
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    change (H.filter (Bare G x)).card + spokes G H x = bareDegree G x at hcut
    omega
#print axioms rank_eleven_unique_small_hub_one_spoke_two_tens_row
end Erdos151.Order67
