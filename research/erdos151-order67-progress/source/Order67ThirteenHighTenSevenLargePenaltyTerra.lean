import Order67ThirteenHighTenSevenFiveWeightRowTerra

/-! A high with at least four high contacts pays two units of weight-five slack. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_high_five_weight_large_penalty {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hHigh : ∀ z∈H,6≤bareDegree G z)
    (hy : y∈H) (hd : 4≤bareContacts G H y)
    (hNo49 : ¬(bareContacts G H y=4 ∧ bareDegree G y=9 ∧ 6≤ordinaryContacts G (lows H) y-purity G y))
    (hNo510 : ¬(bareContacts G H y=5 ∧ bareDegree G y=10)) :
    5*(bareDegree G y-5)+(ordinaryContacts G (lows H) y-purity G y)+2≤19+2*bareContacts G H y := by
  have hGrade := TenSlack.grade_budget ctx hH ha cut hy
  have hCut := (ManyHigh.bare_row_cut (G:=G) (H:=H) y).1
  rw [(ManyHigh.bare_row_cut (G:=G) (H:=H) y).2] at hCut
  change bareContacts G H y+spokes G H y=bareDegree G y at hCut
  obtain ⟨hAB,hB,hFive,_,hLow⟩ := initial_high_caps ctx hH ha hy
  have hRow := eight_neighbour_row_score ctx hH ha hHigh hy (by omega)
  split_ifs at hLow <;> omega

#print axioms rank_ten_high_five_weight_large_penalty
end Erdos151.Order67.RankTenJoint
