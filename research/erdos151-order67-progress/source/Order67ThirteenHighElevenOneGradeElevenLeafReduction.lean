import Order67ThirteenHighElevenOneFourSpokeComplete
import Order67ThirteenHighElevenOneSmallNoA
import Order67ThirteenHighElevenOneSmallContacts

/-! A grade-eleven high with one isolate has at most two spokes and at least six grade-eight leaves. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_grade_eleven_leaf_reduction
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11) :
    spokes G H p ≤ 2 ∧
      (∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7) := by
  have h4 := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hp hp11
  have h3 : spokes G H p ≤ 3 := by
    by_contra! h
    exact rank_eleven_one_eight_four_spoke_impossible c hH hAlpha hOne hp hp11 (by omega)
  have hNo (x : Fin 67) (hx : x ∈ H.filter (Bare G p)) (hx9 : bareDegree G x = 9)
      (hx7 : spokes G H x = 7) : False :=
    rank_eleven_one_eight_small_star_no_a c hH hAlpha hOne hp hp11 h3 hx hx9 hx7
  have h2 := rank_eleven_one_eight_center_no_A_has_at_most_two_spokes c hH hAlpha hOne hp hp11
    (fun x hx h => hNo x hx h.1 h.2)
  exact ⟨h2,hNo⟩

#print axioms rank_eleven_one_eight_grade_eleven_leaf_reduction
end Erdos151.Order67
