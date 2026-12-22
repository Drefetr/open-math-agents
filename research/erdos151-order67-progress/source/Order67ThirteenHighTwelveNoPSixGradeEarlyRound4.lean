import Order67ThirteenHighTwelveNoPSixElevenSixRound4

/-! Grade eleven at seven marked highs consumes at least two units of spoke deficit. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_grade_le_ten_of_spokes_ge_six_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hx : x ∈ H) (hc : 6 ≤ spokes G H x) : bareDegree G x ≤ 10 := by
  have hCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hx
  have hNo (h : bareDegree G x = 11) (h6 : spokes G H x = 6) : False :=
    rank_twelve_no_p_six_excludes_eleven_six_round4 ctx hH hAlpha hP h7 hx h h6
  by_contra! h
  exact hNo (by omega) (by omega)

open Classical in
theorem rank_twelve_no_p_six_grade_scaled_bound_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hx : x ∈ H) (hc : 5 ≤ spokes G H x) : 2 * bareDegree G x ≤ 20 + (7 - spokes G H x) := by
  by_cases h : 6 ≤ spokes G H x
  · have hB := rank_twelve_no_p_six_grade_le_ten_of_spokes_ge_six_round4 ctx hH hAlpha hP h7 hx h
    omega
  have hc5 : spokes G H x = 5 := by omega
  have hB := (bare_degree_le_independence_number G x).trans_eq hAlpha
  by_contra! hn
  have h12 : bareDegree G x = 12 := by omega
  have h4 := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hx h12
  omega

open Classical in
theorem rank_twelve_no_p_six_grade_triple_bound_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hx : x ∈ H) (hc : spokes G H x ≤ 7) :
    3 * bareDegree G x ≤ 30 + 2 * (7 - spokes G H x) := by
  have hB := (bare_degree_le_independence_number G x).trans_eq hAlpha
  by_cases hC : 6 ≤ spokes G H x
  · have h := rank_twelve_no_p_six_grade_le_ten_of_spokes_ge_six_round4 ctx hH hAlpha hP h6 hx hC
    omega
  by_cases hC5 : spokes G H x = 5
  · by_contra! h
    have h12 : bareDegree G x = 12 := by omega
    have hh := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hx h12
    omega
  · omega

#print axioms rank_twelve_no_p_six_grade_le_ten_of_spokes_ge_six_round4
#print axioms rank_twelve_no_p_six_grade_scaled_bound_round4
#print axioms rank_twelve_no_p_six_grade_triple_bound_round4
end Erdos151.Order67
