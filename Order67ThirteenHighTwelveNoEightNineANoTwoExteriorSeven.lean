import Order67ThirteenHighTwelveNoEightNineANoTwoLowHighDegree

/-! At nine A, at most one exterior high besides P has seven spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_no_two_exterior_seven_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7)) (hx7 : spokes G H x = 7)
    (hyH : y ∈ H) (hyA : ¬ (bareDegree G y = 9 ∧ spokes G H y = 7)) (hy7 : spokes G H y = 7)
    (hyx : y ≠ x) : False := by
  have hOne (z : Fin 67) (hzH : z ∈ H)
      (hzA : ¬ (bareDegree G z = 9 ∧ spokes G H z = 7)) (hz7 : spokes G H z = 7) :
      bareContacts G H z ≤ 1 := by
    have hzCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    have hzNe : bareDegree G z ≠ 10 := by
      intro hz10
      have he := rank_twelve_no_eight_nine_a_unique_grade_ten c hH hAlpha hSpokes hA9 hpH hp10 hzH hz10
      subst z
      have hP5 := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
      omega
    have hz8 : bareDegree G z ≤ 8 := by omega
    have hc := (bare_row_cut (G := G) (H := H) z).1
    have he : bareContacts G H z = (bareRow G z ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext w; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  exact rank_twelve_no_eight_nine_a_no_two_low_high_degree c hH hAlpha hSpokes hA9 hpH hp10
    hxH (hOne x hxH hxA hx7) hyH (hOne y hyH hyA hy7) hyx

#print axioms rank_twelve_no_eight_nine_a_no_two_exterior_seven_spokes
end Erdos151.Order67
