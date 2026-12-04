import Order67RootCoverageGroup398ResidueA7
import Order67RootCoverageGroup398ResidueRoot

/-! Physical exclusion of the last topology-398 singleton-cut geometry. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph

theorem no_residue_ambient {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}
    {L : DegreeSixLabel} (h : DegreeSixAmbient G e L) (hMask : L.mask = residueMask)
    (hGrade : ∀ i, L.grade i ≤ 10) (hSpokes : ∀ i, L.spokes i ≤ 7)
    (hNoTD : ∀ i, L.grade i = 10 → L.spokes i ≤ 5) (hRoot : L.grade 13 = 10) : False := by
  have hAdj : residueUpper.neighbors = L.neighbors := by
    funext i
    ext j
    simp [DegreeSixLabel.neighbors, hMask, residueUpper]
  have hCaps (i : Fin 14) : L.spokes i ≤ residueUpper.spokes i := by
    rw [← (residue_cap_matches i).2, hAdj]
    have hDegree := (residue_cap_matches i).1
    rw [hAdj] at hDegree
    exact zero_mark_degree_five_spokes_le_cap hDegree
      (hGrade i) (hSpokes i) (hNoTD i)
  have hGradeUpper (i : Fin 14) : L.grade i ≤ residueUpper.grade i := by
    simp only [DegreeSixLabel.grade, hAdj]
    exact Nat.add_le_add_left (hCaps i) _
  have hEight : ∀ i, L.spokes i ≤ 8 := fun i => (hSpokes i).trans (by decide)
  have hNoA7 : L.grade 12 ≠ 10 :=
    packedGradeRawCheck_no_center (U := residueUpper) (x := 12) (grade := 10)
      h hAdj hGradeUpper hEight (by decide) residue_A7_raw
  have hReduce (i : Fin 14) : L.spokes i ≤ residueReduced.spokes i := by
    rw [residue_reduction_matches]
    by_cases hi : i = 12
    · subst i
      rw [if_pos rfl]
      have hFive := hCaps 12
      change L.spokes 12 ≤ 5 at hFive
      have hD := residue_A7_degree
      rw [hAdj] at hD
      change (L.neighbors 12).card + L.spokes 12 ≠ 10 at hNoA7
      omega
    · rw [if_neg hi]
      exact hCaps i
  have hAdjReduced : residueReduced.neighbors = L.neighbors := by
    funext i
    ext j
    simp [DegreeSixLabel.neighbors, hMask, residueReduced]
  have hGradeReduced (i : Fin 14) : L.grade i ≤ residueReduced.grade i := by
    simp only [DegreeSixLabel.grade, hAdjReduced]
    exact Nat.add_le_add_left (hReduce i) _
  exact packedGradeRawCheck_no_center (U := residueReduced) (x := 13) (grade := 10)
    h hAdjReduced hGradeReduced hEight (by decide) residue_root_raw hRoot

end Erdos151.Order67.RootCoverageGroup398
