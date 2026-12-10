import Order67ThirteenHighTwelveElevenThreeNewHighCount

/-! Old-high grade restriction with a new high in the (11,3) successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
/-- If a maximum successor of an (11,3) bare row selects a new high, every
old high in that row has bare grade at most nine. -/
theorem rank_twelve_eleven_three_new_high_old_high_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hxH : x ∈ H) (hux : Bare G u x) : bareDegree G x ≤ 9 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hux⟩
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hxJ : x ∈ J := hSat.2.1 (mem_inter.mpr ⟨hxB, hxH⟩)
  have hWidth : (B ∩ H).card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at hc
    omega
  have hSub : H.filter (Bare G x) ⊆ (H \ B).erase q := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2.1
    have hyB : y ∉ B := fun hyB => hB hxB hyB hxy.ne hxy
    have hyq : y ≠ q := by
      intro he
      subst y
      exact hJ hxJ hqJ hxy.ne hxy
    exact mem_erase.mpr ⟨hyq, mem_sdiff.mpr ⟨hyH, hyB⟩⟩
  have hqOut : q ∈ H \ B := mem_sdiff.mpr ⟨hqH, hqB⟩
  have hHigh := card_le_card hSub
  change bareContacts G H x ≤ ((H \ B).erase q).card at hHigh
  rw [card_erase_of_mem hqOut, hOutside] at hHigh
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  have hCap := rank_twelve_eleven_three_neighbor_grade_le_ten c hH hAlpha hSpokes huH hu11 hu3 hxH hux
  by_contra! hn
  have hx10 : bareDegree G x = 10 := by omega
  have hx6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
  have hNo6 : spokes G H x ≠ 6 := fun hx6 =>
    rank_twelve_eleven_three_no_ten_six_neighbor c hH hAlpha hSpokes huH hu11 hu3 hxH hux hx10 hx6
  omega

#print axioms rank_twelve_eleven_three_new_high_old_high_grade_le_nine
end Erdos151.Order67
