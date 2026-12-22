import Order67ThirteenHighTwelveNoPSixZeroExceptionGeometry

/-! Pointwise grade bounds for the leaf profile proofs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

theorem rank_twelve_no_p_mark_bare_mate_ordinary
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hup : Bare G u p) : ∀ q ∈ H, G.Adj u q → q = p := by
  intro q hq huq
  exact (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hu hu8 hp hq hup huq).symm

theorem rank_twelve_no_p_mark_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    bareDegree G u ≤ 9 := by
  have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hu
  omega

theorem rank_twelve_no_p_six_high_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : (H.filter fun x => spokes G H x = 8).card = 6)
    (_hu : u ∈ H) : bareDegree G u ≤ 10 :=
  rank_twelve_no_p_six_global_grade_cap_round4 ctx hH hAlpha hP hCount u

theorem rank_twelve_no_p_six_no_ten_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : (H.filter fun x => spokes G H x = 8).card = 6)
    (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≠ 10 :=
  fun hu10 => rank_twelve_no_p_six_excludes_ten_seven_round4 ctx hH hAlpha hP hCount hu hu10 hu7

end Erdos151.Order67
