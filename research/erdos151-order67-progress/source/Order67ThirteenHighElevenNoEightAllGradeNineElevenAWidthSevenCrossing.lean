import Order67ThirteenHighElevenNoEightAllGradeNineElevenACapLift
import Order67ThirteenHighElevenNoEightAllGradeNineElevenALowProfile
import Order67ThirteenHighElevenNoEightAllGradeNineElevenALocalSuccessor

/-! The cap lift opens the five-common-low terminal and forces width seven. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem rank_eleven_eleven_a_width_seven_crossing
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v = 9)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hp6 : spokes G H p ≤ 6) (hq6 : spokes G H q ≤ 6)
    (hA11 : (H.filter (fun v => spokes G H v = 7)).card = 11)
    (hDPair : H \ H.filter (fun v => spokes G H v = 7) = {p,q}) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 11 ∧
      OrdinaryLocal G K ∧ (K ∩ H).card = 7 ∧
      6 ≤ bareContacts G K p ∧ 3 ≤ bareContacts G K q := by
  obtain ⟨hpEq,hqEq,_⟩ := rank_eleven_eleven_a_exception_spokes_eq_six
    ctx hH hAlpha hSp hGrade hpH hqH hpq hp6 hq6 hA11 hDPair
  obtain ⟨_,hCommon,_⟩ := rank_eleven_all_grade_nine_eleven_a_low_profile
    ctx hH hAlpha hSp hGrade hpH hqH hpq hpEq hqEq hA11 hDPair
  exact rank_eleven_eleven_a_exception_forces_seven_width_maximum_of_common_five
    ctx hH hAlpha hGrade hpH hqH hpq hpEq hqEq hCommon

end Erdos151.Order67

#print axioms Erdos151.Order67.rank_eleven_eleven_a_width_seven_crossing
