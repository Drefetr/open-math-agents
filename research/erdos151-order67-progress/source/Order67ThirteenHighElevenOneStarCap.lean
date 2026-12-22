import Order67ThirteenHighElevenOneElevenStar
import Order67ThirteenHighElevenOneTenSixPeer

/-! Every high in the bare row of a grade-eleven hub has grade at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_star_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hx : x ∈ H.filter (Bare G p)) :
    bareDegree G x ≤ 9 := by
  obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
  have hxp : Bare G x p := ⟨hpx.1.symm,fun ⟨z,hxz,hzp⟩ => hpx.2 ⟨z,hzp,hxz⟩⟩
  have hRow := rank_eleven_one_eight_star_bare_high_count c hH hAlpha hOne hp hp11 hx
  obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
  rw [he] at hh
  change bareContacts G H x + spokes G H x = bareDegree G x at hh
  have hMax := (bare_degree_le_independence_number G x).trans_eq hAlpha
  have hp4 := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hp hp11
  by_contra! h
  rcases (show bareDegree G x = 10 ∨ bareDegree G x = 11 by omega) with heq | heq
  · have hs := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH heq
    have hxB : x ∈ ManyHigh.bareRow G p ∩ H :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpx⟩,hxH⟩
    have hDef := single_le_sum (s := ManyHigh.bareRow G p ∩ H) (f := fun z => 7 - spokes G H z)
      (fun _ _ => Nat.zero_le _) hxB
    change 7 - spokes G H x ≤ sevenDeficit G H (ManyHigh.bareRow G p) at hDef
    have hBudget := rank_eleven_one_eight_grade_eleven_row_deficit c hH hAlpha hOne hp hp11
    exact rank_eleven_one_eight_ten_six_no_eleven_peer c hH hAlpha hOne hxH heq
      (by omega) hp hp11 hp4 hxp
  · have hs := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hxH heq
    omega

#print axioms rank_eleven_one_eight_star_grade_cap
end Erdos151.Order67
