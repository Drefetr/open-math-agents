import Order67ThirteenHighTwelveNoEightNineATwoPDeficientGradeNine
import Order67ThirteenHighTwelveNoEightNineATwoPDeficientOneAtMostFive

/-! Two deficient exterior highs are D/R types, with at least one R. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_deficient_d_or_r_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q ≤ 9) (hq6 : spokes G H q ≤ 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s ≤ 9) (hs6 : spokes G H s ≤ 6) (hqs : q ≠ s) :
    bareDegree G q = 9 ∧ bareDegree G s = 9 ∧
      5 ≤ spokes G H q ∧ 5 ≤ spokes G H s ∧
        (spokes G H q = 5 ∨ spokes G H s = 5) := by
  have hGrades := rank_twelve_no_eight_nine_a_two_p_deficient_grade_nine c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs
  have hContacts := rank_twelve_no_eight_nine_a_two_p_deficient_a_contact_lower c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hAtLeast (x : Fin 67) (hxH : x ∈ H)
      (hx : x ∈ ({q,s} : Finset (Fin 67))) : 5 ≤ spokes G H x := by
    have hOne := (hContacts x hx).1
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter (Bare G x)).card)
    have haA := (mem_filter.mp ha).1
    have haType := (mem_filter.mp haA).2
    exact rank_twelve_no_eight_nine_seven_high_neighbor_spokes_ge_five c hH hAlpha hSpokes
      (mem_filter.mp haA).1 haType.1 haType.2 hxH (hSym x a (mem_filter.mp ha).2)
  have hq5 := hAtLeast q hqH (by simp)
  have hs5 := hAtLeast s hsH (by simp)
  have hOne := rank_twelve_no_eight_nine_a_two_p_deficient_one_at_most_five c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs
  omega

#print axioms rank_twelve_no_eight_nine_a_two_p_deficient_d_or_r_profile
end Erdos151.Order67
