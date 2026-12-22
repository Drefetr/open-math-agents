import Order67ThirteenHighElevenZeroTenSixComplete
import Order67ThirteenHighElevenZeroSixSpokeTenCut

/-! The six-spoke pointwise grade bound under a maximum bare grade of ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_six_spoke_grade_deficit_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10) :
    ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x) := by
  intro x hx
  by_contra! hn
  have hb := hGrade x hx
  have hs := hSp x hx
  exact rank_eleven_zero_eights_no_ten_six_of_grade_cap c hH hAlpha hZero hGrade
    hx (by omega) (by omega)

#print axioms rank_eleven_six_spoke_grade_deficit_cap
end Erdos151.Order67
