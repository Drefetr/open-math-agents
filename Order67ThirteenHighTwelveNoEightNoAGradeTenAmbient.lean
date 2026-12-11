import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthNineRetained
import Order67ThirteenHighTwelveNoEightNoNineSevenFinish

/-! The small-z maximum profile feeds into the complete width-nine leaf successor. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_noA_small_z_excludes_grade_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3) :
    ∀ p ∈ H, bareDegree G p ≠ 10 := by
  intro p hpH hp10
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hTwenty : 20 ≤ 2 * X.card + Z.card := by simpa [X, Z] using hBudget.2.1
  have hz3 : Z.card ≤ 3 := by simpa [X, Z] using hz
  have hWidthLower : 9 ≤ X.card := by omega
  obtain ⟨hWidthEq, hProfile⟩ :=
    rank_twelve_no_eight_noA_small_z_grade_ten_forces_tight_width_nine_profile
      ctx hH hAlpha hSp hNoA hI hI12 hz hWidthLower hpH hp10
  have hZCard : Z.card = 3 := by simpa [X, Z] using hProfile.1
  obtain ⟨v, hvZ⟩ := card_pos.mp (by rw [hZCard]; norm_num : 0 < Z.card)
  have hvZ' : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7) := by
    simpa [X, Z] using hvZ
  have hGeometry := rank_twelve_no_eight_noA_width_nine_exact_crossing_geometry
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidthEq hpH hp10
  have hpv : Bare G p v := hGeometry.1 v hvZ
  exact rank_twelve_no_eight_noA_width_nine_grade_ten_impossible
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidthEq hpH hp10 hvZ' hpv

open Classical in
theorem rank_twelve_no_eight_noA_small_z_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3) : False := by
  have hNoTen := rank_twelve_no_eight_noA_small_z_excludes_grade_ten
    ctx hH hAlpha hSp hNoA hI hI12 hz
  have hGrade10 : ∀ v ∈ H, bareDegree G v ≤ 10 := by
    intro v hv
    exact rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hv
  have hGrade9 : ∀ v ∈ H, bareDegree G v ≤ 9 := by
    intro v hv
    have h10 := hGrade10 v hv
    have hnt := hNoTen v hv
    omega
  have hNoNineSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8 := by
    intro v hvH hv7
    have hTen := hNoTen v hvH
    have hb := hGrade9 v hvH
    by_contra! hb9
    have hbCase : bareDegree G v = 9 ∨ bareDegree G v = 10 := by omega
    rcases hbCase with hb9 | hb10
    · exact (hNoA v hvH hb9) hv7
    · exact hTen hb10
  exact rank_twelve_no_eight_grade_nine_or_below_with_no_nine_seven_impossible
    ctx hH hAlpha hSp hGrade9 hNoNineSeven

end Erdos151.Order67

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_small_z_excludes_grade_ten
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_small_z_impossible
