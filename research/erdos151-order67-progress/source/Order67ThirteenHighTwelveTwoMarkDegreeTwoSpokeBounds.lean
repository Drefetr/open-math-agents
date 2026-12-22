import Order67ThirteenHighTwelveLocalEndpoint

/-! Two high contacts turn grades eight and nine into six and seven spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem degree_two_high_spoke_bounds
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (hTwo : (bareRow G v ∩ H).card = 2) :
    (8 ≤ bareDegree G v → 6 ≤ spokes G H v) ∧
      (bareDegree G v = 9 → spokes G H v = 7) := by
  have hc := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
  omega

theorem high_five_grade_ten_at_most_five_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (hFive : (bareRow G v ∩ H).card = 5) (hGrade : bareDegree G v ≤ 10) :
    spokes G H v ≤ 5 := by
  have hc := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
  omega

#print axioms degree_two_high_spoke_bounds
#print axioms high_five_grade_ten_at_most_five_spokes
end Erdos151.Order67.AfterIsolation
