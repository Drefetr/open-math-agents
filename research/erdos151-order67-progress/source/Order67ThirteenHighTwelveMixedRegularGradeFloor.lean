import Order67ThirteenHighTwelveMixedFourPrivate
import Order67ThirteenHighTwelveMarkedTwoLargeHighs
import Order67ThirteenHighTwelvePrivatePoolFromSplit

/-! The unmarked half of a saturated row forces grade eight even on omitted highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem rank_twelve_original_two_regular_grades_eight_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (H.filter (fun z => spokes G H z = 8)).card = 3 →
    (∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2) →
      (∀ z ∈ H, 8 ≤ bareDegree G z ∧ bareDegree G z ≤ 9) ∧
      (∃ z ∈ H, spokes G H z = 6 ∧ bareDegree G z = 8) := by
  intro H hm hTwo
  have hH : H.card = 13 := hc
  have hLow (l : Fin 67) (hl : l ∉ H) : bareDegree G l ≤ 5 := by
    by_contra! hh
    exact hl (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have h := original_graph_after_isolation hG hc hn ha (show 1 ≤ (H.filter (fun z => spokes G H z = 8)).card by omega)
  have hCap (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 := by
    by_cases h8 : spokes G H z = 8
    · exact (marked_grade h z hz h8).le.trans (by decide)
    · have ht := hTwo z hz h8
      have hc := ctx.spokesCap z hz
      have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
      omega
  have hSeven (z : Fin 67) (hz : z ∈ H) (h9 : bareDegree G z = 9) : spokes G H z = 7 := by
    have h8 : spokes G H z ≠ 8 := fun h8 => (by omega : bareDegree G z ≠ 8) (marked_grade h z hz h8)
    have ht := hTwo z hz h8
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (H.filter (fun z => spokes G H z = 8)).card)
  obtain ⟨f⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have hLarge := marked_row_two_large_highs ctx hH ha (fun _ hz => (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2)
    h (mem_filter.mp hu).1 (mem_filter.mp hu).2 f
  obtain ⟨x,hx'⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hLarge)
  have hx := (mem_inter.mp (mem_filter.mp hx').1).2
  have hx9 := (hCap x hx).antisymm (mem_filter.mp hx').2
  obtain ⟨e,_,_,_,_,_,hLoss,_,hCross,_⟩ := three_marks_two_regular_nine_seven_root_incidence
    ctx hH ha h hm hCap hTwo hx hx9 (hSeven x hx hx9)
  let S := e.J ∩ H
  have hAll (y : Fin 67) (hy : y ∈ H) : 8 ≤ bareDegree G y := by
    by_cases hM : spokes G H y = 8
    · exact (marked_grade h y hy hM).ge
    have hy2 := hTwo y hy hM
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    by_cases hyJ : y ∈ e.J
    · have hs := single_le_sum (f := fun j => 7-spokes G H j) (fun _ _ => Nat.zero_le _)
        (mem_inter.mpr ⟨hyJ,hy⟩ : y ∈ S)
      change 7-spokes G H y ≤ e.deficit at hs
      omega
    have hEdge : ∃ j ∈ S, Bare G y j ∧ bareDegree G j = 9 := by
      by_contra! hNo
      have hEach (j : Fin 67) (hj : j ∈ S) : (if Bare G y j then 1 else 0) ≤ 7-spokes G H j := by
        split
        · rename_i hb
          have hjH := (mem_inter.mp hj).2
          have hOff : spokes G H j ≠ 8 := fun h8 => (h.1 j hjH h8).1 y hy hb.1.symm
          have h2 := hTwo j hjH hOff
          have h9 := hCap j hjH
          have hn9 := hNo j hj hb
          have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) j
          omega
        · exact Nat.zero_le _
      have hs := sum_le_sum hEach
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hs
      change bareContacts G S y ≤ e.deficit at hs
      have hh : bareContacts G S y = 2 := hCross y (mem_sdiff.mpr ⟨hy,hyJ⟩)
      omega
    obtain ⟨j,hj,hb,h9⟩ := hEdge
    have hjH := (mem_inter.mp hj).2
    by_contra! hy7
    have he := (nine_seven_neighbour_forces_four_private ctx hH ha h hm hCap hTwo hjH h9
      (hSeven j hjH h9) hy (flipBare hb) (by omega)).1
    omega
  refine ⟨fun z hz => ⟨hAll z hz,hCap z hz⟩,?_⟩
  by_contra! hNo
  apply Reservoir.no_regular_marks_from_split hG hc hn ha hm
  intro z hz hOff
  have ht := hTwo z hz hOff
  have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
  have h8 := hAll z hz
  have h9 := hCap z hz
  have hn8 : bareDegree G z ≠ 8 := fun h8z =>
    hNo z hz (show spokes G H z = 6 by omega) h8z
  change bareDegree G z = 9 ∧ spokes G H z = 7
  omega

#print axioms rank_twelve_original_two_regular_grades_eight_nine
end Erdos151.Order67.AfterIsolation
