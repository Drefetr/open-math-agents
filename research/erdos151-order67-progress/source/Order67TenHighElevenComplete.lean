import Order67TenHighElevenGradeBounds
import Order67TenHighElevenRanks
import Order67TenHighElevenRigidity
import Order67TenHighElevenEightSpokeExit
import Order67TenHighSevenSpokeGrades
import Order67TenHighSevenSpokeExit

/-! Complete the ten-high alpha-eleven branch from the checked rank refinements. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.eleven_impossible (c : Context G H)
    (hAlpha : G.indepNum = 11) : False := by
  have hAlphaLe : G.indepNum ≤ 11 := by omega
  have hSpoke8 := c.eleven_spokes_eight hAlpha
  have hEightGrade : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v ≤ 9 := by
    intro v hv h8
    exact c.eleven_eight_spokes_grade_bound hAlpha hSpoke8 hv h8
  have hSevenGrade : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9 := by
    intro v hv h7
    exact c.eleven_seven_spokes_grade_bound hAlpha hSpoke8 hv h7
  have hSixGrade : ∀ v ∈ H, spokes G H v = 6 → bareDegree G v ≤ 10 := by
    intro v hv h6
    exact c.eleven_six_spokes_grade_bound hAlpha hSpoke8 hv h6
  have hPure : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8 := by
    intro v hv h8
    exact c.eleven_eight_spokes_grade_of_bounds hAlpha hSpoke8
      hEightGrade hSevenGrade hSixGrade hv h8
  have hGrade : ∀ v ∈ H, bareDegree G v ≤ 10 := by
    intro v hv
    exact c.eleven_bare_grade_le_ten_of_bounds hAlpha hSpoke8
      hEightGrade hSevenGrade hSixGrade v
  have hSpoke7 : ∀ v ∈ H, spokes G H v ≤ 7 := by
    intro v hv
    exact c.eleven_spokes_at_most_seven_of_rigidity hAlpha hSpoke8
      hPure hGrade hSevenGrade hv
  have hSevenGrade8 : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8 := by
    intro v hv h7
    exact c.seven_spokes_grade_le_eight_at_most_eleven hAlphaLe hSpoke7
      hGrade hSevenGrade hv h7
  have hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4 := by
    intro v hv h10
    exact c.grade_ten_spokes_le_four_at_most_eleven hAlphaLe hSpoke7
      hGrade hSevenGrade8 hv h10
  have hSpoke6 : ∀ v ∈ H, spokes G H v ≤ 6 := by
    intro v hv
    exact c.seven_spokes_excluded_at_most_eleven hAlphaLe hSpoke7
      hGrade hSevenGrade8 hTenSpokes hv
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI : G.IsIndepSet I := hMax.isIndepSet
  have hI11 : I.card = 11 := hMax.card_eq.trans hAlpha
  have hWidth : 4 ≤ (I ∩ H).card := by
    exact c.maximum_four_highs (by omega) (by omega) hI (by omega)
  have hCap := c.effective_rank_cap hI (s := 6) (fun v hv =>
    hSpoke6 v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (by rw [hAlpha]; exact hI11)) hI11
  change 74 ≤ effective G I at hFloor
  omega

#print axioms Context.eleven_impossible

end
end Erdos151.Order67.TenHighThirteen
