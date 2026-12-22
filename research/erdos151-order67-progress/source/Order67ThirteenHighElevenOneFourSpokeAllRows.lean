import Order67ThirteenHighElevenOneFourSpokeLinks
import Order67ThirteenHighElevenOneFourSpokeAStart
import Order67ThirteenHighElevenOneFourSpokeNoXI
import Order67ThirteenHighElevenOneFourSpokeLocalRows

/-! Residual highs at a grade-eleven four-spoke hub have exactly two bare contacts on each side. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_four_spoke_local_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) (hu : u ∈ H) (hu9 : bareDegree G u = 9)
    (hu7 : spokes G H u = 7) (hpu : Bare G u p) :
    let W := (H \ insert p (isolates G H)) \ H.filter (Bare G p)
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧
      p ∈ J ∧ (J ∩ W).card = 2 ∧
      (∀ x ∈ J ∩ W, bareDegree G x = 10) ∧
      H.filter (Bare G u) ⊆ J ∧ 8 ≤ bareContacts G J u ∧ (∑ x ∈ J, bareDegree G x) ≤ 69 := by
  intro W
  rcases rank_eleven_one_eight_four_spoke_a_successor c hH hAlpha hOne hu hu9 hu7 hp hpu hp4 with ht | ht
  · obtain ⟨J,hJ,hJ10,hF4,hLoc,_,hKeep,hContacts,hRaw⟩ := ht
    have hpJ : p ∈ J := hKeep (mem_filter.mpr ⟨hp,hpu⟩)
    obtain ⟨hZ,_,hW,hB⟩ := rank_eleven_one_eight_four_spoke_local_rows c hH hAlpha hOne hp hp11 hp4
      hJ hJ10 hF4 hpJ hRaw
    exact ⟨J,hJ,hJ10,hLoc,hpJ,hZ,hW,hKeep,hContacts,hB⟩
  · obtain ⟨J,hJ,hJ11,hF6,_,hpJ,hδ,hRaw⟩ := ht
    exact False.elim (rank_eleven_one_eight_four_spoke_no_xi c hH hAlpha hOne hp hp11 hp4
      hJ hJ11 hF6 hpJ hδ hRaw)

#print axioms rank_eleven_one_eight_four_spoke_local_terminal

open Classical in
theorem rank_eleven_one_eight_four_spoke_all_residual_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) :
    let S := H.filter (Bare G p)
    let W := (H \ insert p (isolates G H)) \ S
    ∀ w ∈ W, bareDegree G w = 10 ∧ spokes G H w = 6 ∧
      bareContacts G W w = 2 ∧ bareContacts G S w = 2 := by
  intro S W w hw
  obtain ⟨x,hx,hxw,hx9,hx7⟩ := rank_eleven_one_eight_four_spoke_links c hH hAlpha hOne hp hp11 hp4 w hw
  obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
  have hxp : Bare G x p := ⟨hpx.1.symm,fun ⟨z,hxz,hzp⟩ => hpx.2 ⟨z,hzp,hxz⟩⟩
  obtain ⟨J,hJ,_,_,_,hZ,hGrade,hKeep,_,_⟩ := rank_eleven_one_eight_four_spoke_local_terminal
    c hH hAlpha hOne hp hp11 hp4 hxH hx9 hx7 hxp
  have hwH := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
  have hwJ := hKeep (mem_filter.mpr ⟨hwH,hxw⟩)
  have hwZ : w ∈ J ∩ W := mem_inter.mpr ⟨hwJ,hw⟩
  have hw10 := hGrade w hwZ
  have hw6 := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hwH hw10
  obtain ⟨hW,hRest⟩ := rank_eleven_one_eight_four_spoke_remainder c hH hAlpha hOne hp hp11 hp4
  change W.card = 4 at hW
  obtain ⟨hS2,hEq,_⟩ := hRest w hw
  change bareContacts G S w ≤ 2 at hS2
  change bareContacts G H w = bareContacts G S w + bareContacts G W w at hEq
  have hSub : W.filter (Bare G w) ⊆ W \ (J ∩ W) := by
    intro y hy
    obtain ⟨hyW,hwy⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨hyW,fun h => hJ hwJ (mem_inter.mp h).1 hwy.1.ne hwy.1⟩
  have hCap := card_le_card hSub
  have hh : (J ∩ W).card = 2 := hZ
  rw [card_sdiff_of_subset inter_subset_right,hW,hh] at hCap
  change bareContacts G W w ≤ 4 - 2 at hCap
  obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) w
  rw [hRow] at hCut
  change bareContacts G H w + spokes G H w = bareDegree G w at hCut
  exact ⟨hw10,by omega,by omega,by omega⟩

#print axioms rank_eleven_one_eight_four_spoke_all_residual_rows
end Erdos151.Order67
