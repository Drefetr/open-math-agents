import Order67ThirteenHighElevenZeroSixSpokeMixedWidthSix
import Order67ThirteenHighElevenZeroSixSpokeMixedWidthSeven
import Order67ThirteenHighElevenZeroSixSpokeMixedCoverCertSix
import Order67ThirteenHighElevenZeroSixSpokeMixedCoverCertSevenComplete

/-! Bare grade at most nine and at most six low spokes force a nine-six high at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_grade_nine_six_spokes_requires_nine_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) :
    ∃ u ∈ H, bareDegree G u = 9 ∧ spokes G H u = 6 := by
  by_contra! hn
  have hNo (x : Fin 67) (hx : x ∈ H) (hx9 : bareDegree G x = 9) : spokes G H x ≤ 5 := by
    have h := hSp x hx
    have hne := hn x hx hx9
    omega
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have hI11 := hI.2.trans hAlpha
  have h := (rank_eleven_six_spoke_no_nine_six_maximum_profile c hH hAlpha hSp hGrade hNo hI.1 hI11).2
  rcases h with ⟨h6,_,_⟩ | ⟨h7,_⟩
  · exact rank_eleven_mixed_width_six_impossible mixedSixCheck_all c hH hAlpha hSp hGrade hNo hI.1 hI11 h6
  · exact rank_eleven_mixed_width_seven_impossible mixedSevenCheck_all c hH hAlpha hSp hGrade hNo hI.1 hI11 h7

#print axioms rank_eleven_grade_nine_six_spokes_requires_nine_six
end Erdos151.Order67
