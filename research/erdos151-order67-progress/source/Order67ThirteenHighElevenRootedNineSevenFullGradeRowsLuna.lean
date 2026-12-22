import Order67ThirteenHighElevenRootedNineSevenProjectionLuna
import Order67ThirteenHighElevenLowCertificateRows

/-! Project the complete grade-nine population into the rooted 13-label
model and carry an actual certificate row for every grade-nine label. This
bridge is independent of the finite crossing-table compilation. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open RankTwelveSupport
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankElevenLowIncidence
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}

noncomputable def rootedGradeNineLabels
    (G : SimpleGraph (Fin 67)) (f : Fin 13 ↪ Fin 67) : Finset (Fin 13) :=
  Finset.univ.filter (fun i => bareDegree G (f i) = 9)

/-- Every projected grade-nine label has its actual terminal and full
retained-low row certificate, not merely the raw numerical floor. -/
def rootedActualGradeNineRows
    (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (f : Fin 13 ↪ Fin 67) : Prop :=
  let Y := H.filter (fun z => bareDegree G z = 9)
  ∀ i ∈ rootedGradeNineLabels G f,
    ∃ e : Endpoint G H (bareRow G (f i)),
      let S := e.J ∩ H
      let R := retained G H e.J (f i)
      RankElevenLowIncidence.Feasible G H Y (f i) S e.J.card ∧
      RankElevenLowIncidence.need G (f i) S e.J.card ≤ R.card ∧
      (∑ j ∈ RankElevenLowIncidence.omitted H S (f i),
        (bareContacts G R j - (2 - bareContacts G S j))) ≤
          4 * S.card - RankElevenLowIncidence.spent G H Y S (f i) e.J.card

theorem rooted_nine_seven_project_complete_grade_rows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hSpokes : ∀ y ∈ H, ElevenHighThirteen.spokes G H y ≤ 7)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9)
    (hp7 : ElevenHighThirteen.spokes G H p = 7) :
    ∃ (e : Endpoint G H (bareRow G p)) (o : Fin 7 ↪ Fin 67)
      (B : SimpleGraph (Fin 7)) (m : Fin 6 → Nat) (f : Fin 13 ↪ Fin 67)
      (i₀ : Fin 7),
      e.J.card = 11 ∧ G.IsIndepSet e.J ∧ OrdinaryLocal G e.J ∧ e.width = 6 ∧
      univ.map o = H \ e.J ∧ o i₀ = p ∧
      (∀ i j, B.Adj i j ↔ Bare G (o i) (o j)) ∧ Monotone m ∧
      (∀ j, m j < 2^7) ∧ univ.map f = H ∧
      (∀ i j, (indexedCut (r := 7) (w := 6) (by omega) B m).Adj i j ↔
        Bare G (f i) (f j)) ∧
      (∀ i : Fin 7, f (cutIndex (r := 7) (w := 6) (by omega) (.inl i)) = o i) ∧
      (∀ j : Fin 6, f (insideLabel (r := 7) (w := 6) (by omega) j) ∈ e.J ∩ H) ∧
      (∀ x ∈ e.J ∩ H, bareDegree G x = 9) ∧
      Finset.map f (rootedGradeNineLabels G f) =
        H.filter (fun z => bareDegree G z = 9) ∧
      cutIndex (r := 7) (w := 6) (by omega) (.inl i₀) ∈ rootedGradeNineLabels G f ∧
      (∀ j : Fin 6, insideLabel (r := 7) (w := 6) (by omega) j ∈
        rootedGradeNineLabels G f) ∧
      rootedActualGradeNineRows G H f := by
  classical
  obtain ⟨e, o, B, m, f, hFields⟩ :=
    rooted_nine_seven_crossing_projection ctx hH hAlpha hGrade hSpokes hpH hp9 hp7
  rcases hFields with ⟨hSize, hFields⟩
  rcases hFields with ⟨hWidth, hFields⟩
  rcases hFields with ⟨hFloor, hFields⟩
  rcases hFields with ⟨hpNot, hFields⟩
  rcases hFields with ⟨hRootContacts, hFields⟩
  rcases hFields with ⟨hCardHigh, hFields⟩
  rcases hFields with ⟨hGrades, hFields⟩
  rcases hFields with ⟨hOld, hFields⟩
  rcases hFields with ⟨hRetLow, hFields⟩
  rcases hFields with ⟨hOther, hFields⟩
  rcases hFields with ⟨hO, hFields⟩
  rcases hFields with ⟨hB, hFields⟩
  rcases hFields with ⟨hm, hFields⟩
  rcases hFields with ⟨hmBound, hFields⟩
  rcases hFields with ⟨hMap, hFields⟩
  rcases hFields with ⟨hAdj, hFields⟩
  rcases hFields with ⟨hLeft, hFields⟩
  rcases hFields with ⟨hRight, hOnto⟩
  have hpOutside : p ∈ H \ e.J := Finset.mem_sdiff.mpr ⟨hpH, hpNot⟩
  have hpMap : p ∈ univ.map o := by rw [hO]; exact hpOutside
  obtain ⟨i₀, hi₀, hRoot⟩ := Finset.mem_map.mp hpMap
  let Y := rootedGradeNineLabels G f
  have hYMap : Finset.map f Y = H.filter (fun z => bareDegree G z = 9) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, hfi⟩ := Finset.mem_map.mp hz
      have hiz : bareDegree G (f i) = 9 := (Finset.mem_filter.mp hi).2
      have hzH : f i ∈ H := by
        rw [← hMap]
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rw [← hfi]
      exact Finset.mem_filter.mpr ⟨hzH, hiz⟩
    · intro hz
      have hzH : z ∈ H := (Finset.mem_filter.mp hz).1
      have hz9 : bareDegree G z = 9 := (Finset.mem_filter.mp hz).2
      have hzMap : z ∈ univ.map f := by rw [hMap]; exact hzH
      obtain ⟨i, hi, hfi⟩ := Finset.mem_map.mp hzMap
      have hiY : i ∈ Y := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [hfi] using hz9
      exact Finset.mem_map.mpr ⟨i, hiY, hfi⟩
  have hRootY : cutIndex (r := 7) (w := 6) (by omega) (.inl i₀) ∈ Y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hLeft i₀, hRoot]
    exact hp9
  have hInsideY (j : Fin 6) :
      insideLabel (r := 7) (w := 6) (by omega) j ∈ Y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact hGrades _ (hRight j)
  have hRows : rootedActualGradeNineRows G H f := by
    intro i hi
    have hfi9 : bareDegree G (f i) = 9 := (Finset.mem_filter.mp hi).2
    obtain ⟨ei, hcert⟩ :=
      RankElevenLowIncidence.actual_grade_nine_certificate_row ctx hAlpha hGrade hfi9
    exact ⟨ei, hcert⟩
  exact ⟨e, o, B, m, f, i₀, hSize, e.independent, e.isLocal, hWidth,
    hO, hRoot, hB, hm, hmBound, hMap, hAdj, hLeft, hRight, hGrades, hYMap, hRootY,
    hInsideY, hRows⟩

#print axioms rootedGradeNineLabels
#print axioms rootedActualGradeNineRows
#print axioms rooted_nine_seven_project_complete_grade_rows

end Erdos151.Order67
