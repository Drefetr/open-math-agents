import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthElevenZFivePair

/-! The adjacent-pair exclusion and the five-spoke mate theorem rule out
five-spoke degree-ten hubs at width eleven when there are at most five
selected (8,7) vertices. -/
namespace Erdos151.Order67

open Classical
open ElevenHighThirteen (spokes)

theorem rank_twelve_no_eight_noA_width_eleven_z_five_grade_ten_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) : spokes G H p ≤ 4 := by
  have hpSp := rank_twelve_no_eight_grade_ten_spokes_le_five
    ctx hH hAlpha hSp hpH hp10
  by_contra! hgt
  have hp5 : spokes G H p = 5 := by omega
  obtain ⟨q, hqH, hq10, hpq⟩ :=
    rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
      ctx hH hAlpha hSp hNoA hpH hp10 hp5
  exact rank_twelve_no_eight_noA_width_eleven_z_five_adjacent_grade_tens_impossible
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hqH hq10 hpq

#print axioms rank_twelve_no_eight_noA_width_eleven_z_five_grade_ten_spokes_le_four

end Erdos151.Order67
