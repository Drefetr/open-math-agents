import Order67ThirteenHighTenSevenNeighbourContactsTerra
import Order67ThirteenHighTenCrossBudget

/-! A sharp row score from the rank-ten pointwise grade cutoff. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_high_seven_two_weight_row {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hHigh : ∀ z∈H,6≤bareDegree G z)
    (hy : y∈H) (hp : 1≤bareContacts G H y)
    (hNo : ¬(bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7))
    (hNo49 : ¬(bareContacts G H y=4 ∧ bareDegree G y=9 ∧ 6≤ordinaryContacts G (lows H) y-purity G y))
    (hNo510 : ¬(bareContacts G H y=5 ∧ bareDegree G y=10)) :
    7*(bareDegree G y-5)+2*(ordinaryContacts G (lows H) y-purity G y)≤35+bareContacts G H y := by
  have h6 := hHigh y hy
  have hGrade := TenSlack.grade_budget ctx hH ha cut hy
  have hCut := (ManyHigh.bare_row_cut (G:=G) (H:=H) y).1
  rw [(ManyHigh.bare_row_cut (G:=G) (H:=H) y).2] at hCut
  change bareContacts G H y+spokes G H y=bareDegree G y at hCut
  obtain ⟨hAB,hB,hFive,_,hLow⟩ := initial_high_caps ctx hH ha hy
  have hRow := eight_neighbour_row_score ctx hH ha hHigh hy hp
  by_cases hh : bareContacts G H y≤3
  · have hb9 : bareDegree G y≤9 := hFive (by omega)
    have hThin := thin_high_low_score ctx ha h6 hb9 hh
      (fun he => grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha
        (fun z hz => (by decide : 5≤6).trans (hHigh z hz)) he hh)
    split_ifs at hLow <;> omega
  · split_ifs at hLow <;> omega

#print axioms rank_ten_high_seven_two_weight_row
end Erdos151.Order67.RankTenJoint
