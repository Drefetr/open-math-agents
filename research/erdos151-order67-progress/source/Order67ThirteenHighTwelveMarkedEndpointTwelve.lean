import Order67ThirteenHighTwelveNoEarlyMarked

/-! All marked (9,8) endpoints under the Section 2 cap have order twelve. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_marked_endpoint_twelve
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hm : e.marks.card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) :
    4 ≤ e.marks.card ∧ e.J.card = 12 ∧ e.width = 7 ∧ e.markCount + 1 = e.marks.card ∧
      88 ≤ e.raw ∧ e.deficit + 4 ≤ e.marks.card := by
  have hh := gen03_marked_endpoint_shape e ctx hH hAlpha hP hm hGrade huH hu9 hu8 huJ
  rcases hh with hEarly | hFinal
  · obtain ⟨hm4,hn11,hw5,hk3,hr79,hd4⟩ := hEarly
    exact (gen03_no_early_marked_endpoint e ctx hH hAlpha hP hGrade huH hu8 huJ hm4 hn11 hw5 hk3 hr79 hd4).elim
  · exact hFinal

#print axioms gen03_marked_endpoint_twelve
end Erdos151.Order67.LocalEndpoint
