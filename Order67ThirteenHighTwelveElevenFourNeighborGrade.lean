import Order67ThirteenHighTwelveElevenThreeFinish

/-! High-grade restrictions around an (11,3) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
/-- Every high bare neighbor of an (11,3) hub has grade at most ten. -/
theorem rank_twelve_eleven_four_neighbor_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hxH : x ∈ H) (hux : Bare G u x) : bareDegree G x ≤ 10 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hux⟩
  have hWidth : (B ∩ H).card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 6 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at hc
    omega
  have hSub : H.filter (Bare G x) ⊆ H \ B := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2.1
    have hyB : y ∉ B := fun hyB => hB hxB hyB hxy.ne hxy
    exact mem_sdiff.mpr ⟨hyH, hyB⟩
  have hHigh := card_le_card hSub
  change bareContacts G H x ≤ (H \ B).card at hHigh
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
  by_contra! hn
  have hx11 : bareDegree G x = 11 := by omega
  have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hx11
  omega

#print axioms rank_twelve_eleven_four_neighbor_grade_le_ten
end Erdos151.Order67
