import Order67ThirteenHighTwelveNoPTenMixedBare
import Order67ThirteenHighTwelveNoPLargeNoMixed
/-! Ten eight-spoke highs force all three exterior highs to be active (9,7) centers. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_all_centers_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    ∀ p ∈ H \ H.filter (fun x => spokes G H x = 8),
      spokes G H p = 7 ∧ bareDegree G p ≤ 9 ∧
      ∃ u ∈ H.filter (fun x => spokes G H x = 8), Bare G u p := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  have hBig : 8 ≤ U.card := by change U.card = 10 at h10; omega
  have hMixed : ∃ u ∈ U, ∃ p ∈ X, G.Adj u p := by
    by_contra hn
    have hNo : ∀ u ∈ H, spokes G H u = 8 → ∀ p ∈ H, spokes G H p ≠ 8 → ¬ G.Adj u p := by
      intro u hu hu8 p hp hp8 hup
      exact hn ⟨ u,mem_filter.mpr ⟨ hu,hu8⟩,p,mem_sdiff.mpr ⟨ hp,fun h => hp8 (mem_filter.mp h).2⟩,hup⟩
    exact rank_twelve_no_p_large_no_mixed_eight_spokes_impossible ctx hH hAlpha hP hBig hNo
  obtain ⟨ u,huU,p,hpX,hup⟩ := hMixed
  have huH := (mem_filter.mp huU).1
  have hu8 := (mem_filter.mp huU).2
  have hpH := (mem_sdiff.mp hpX).1
  have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨ hpH,he⟩)
  obtain ⟨ J,hJ,hJ12,hJ7,hJX,hJ6,hRet,hp7,hCols⟩ :=
    rank_twelve_no_p_ten_mixed_probe ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  have hpBare := rank_twelve_no_p_ten_mixed_bare ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  have hCenter (x : Fin 67) (hxX : x ∈ X) :
      spokes G H x = 7 ∧ ∃ y ∈ U, Bare G y x := by
    by_cases hxp : x = p
    · subst x; exact ⟨ hp7,u,huU,hpBare⟩
    have hxH := (mem_sdiff.mp hxX).1
    have hx8 : spokes G H x ≠ 8 := fun he => (mem_sdiff.mp hxX).2 (mem_filter.mpr ⟨ hxH,he⟩)
    have hxJ : x ∉ J := by
      intro hxJ
      have hxJX : x ∈ J ∩ X := mem_inter.mpr ⟨ hxJ,hxX⟩
      rw [hJX] at hxJX
      exact hxp (mem_singleton.mp hxJX)
    have hxu : x ≠ u := by intro he; subst x; exact hx8 hu8
    have hh := hCols x (mem_erase.mpr ⟨ hxu,mem_sdiff.mpr ⟨ hxH,hxJ⟩⟩)
    have hxU : x ∉ U := (mem_sdiff.mp hxX).2
    change (if x ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) x at hh
    rw [if_neg hxU] at hh
    obtain ⟨ y,hy,hxy⟩ := rank_twelve_two_crossings_has_selected_eight hJX hh
    have hyU : y ∈ U := (mem_inter.mp hy).2
    have hyH := (mem_filter.mp hyU).1
    have hy8 := (mem_filter.mp hyU).2
    obtain ⟨ J',_,_,_,_,_,_,hx7,_⟩ :=
      rank_twelve_no_p_ten_mixed_probe ctx hH hAlpha hP h10 hyH hy8 hxH hx8 hxy.1.symm
    exact ⟨ hx7,y,hyU,flipBare hxy⟩
  intro x hxX
  change x ∈ X at hxX
  obtain ⟨ hx7,y,hyU,hyx⟩ := hCenter x hxX
  have hxH := (mem_sdiff.mp hxX).1
  have hb := (bare_degree_le_independence_number G x).trans hAlpha.le
  have h11 : bareDegree G x ≠ 11 := fun h => rank_twelve_seven_eleven_impossible ctx hH hAlpha hxH h hx7
  have h12 : bareDegree G x ≠ 12 := by
    intro h
    have hh := rank_twelve_eight_degree_twelve_spokes_le_five ctx hH hAlpha hxH h
    omega
  have hTen : bareDegree G x ≠ 10 := fun h => rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP hBig hxH h hx7
  exact ⟨ hx7,by omega,y,hyU,hyx⟩
#print axioms rank_twelve_no_p_ten_mixed_all_centers_round4
end Erdos151.Order67
