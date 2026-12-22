import Order67ThirteenHighElevenRootedNineSevenFiniteRowTestLuna

/-! Original-graph interface to the checked finite rooted row tests. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankTwelveSupport
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}

theorem original_rooted_grade_nines_have_finite_rows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 11)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9)
    (hp7 : spokes G H p = 7) :
    ∃ (f : Fin 13 ↪ Fin 67) (F : SimpleGraph (Fin 13)),
      univ.map f = H ∧
      (∀ i j, F.Adj i j ↔ Bare G (f i) (f j)) ∧
      (∀ y ∈ H, bareDegree G y = 9 →
        ∃ i S n, f i = y ∧
          rootedFiniteRawRowTestBool F i S n = true) := by
  obtain ⟨e, o, B, m, f, i₀, hSize, hIndependent, hLocal, hWidth, hO, hRoot,
    hB, hm, hmBound, hImage, hAdj, hLeft, hRight, hGrades, hYImage, hRootY,
    hInsideY, hRows⟩ :=
      rooted_nine_seven_project_complete_grade_rows ctx hH hAlpha hGrade hSpokes
        hpH hp9 hp7
  let F : SimpleGraph (Fin 13) :=
    indexedCut (r := 7) (w := 6) (by omega) B m
  have hAdjF : ∀ i j, F.Adj i j ↔ Bare G (f i) (f j) := by
    simpa [F] using hAdj
  have hFinite : ∀ i ∈ rootedGradeNineLabels G f,
      ∃ S : Finset (Fin 13), ∃ n : Nat,
        rootedFiniteRawRowTestBool F i S n = true :=
    rooted_projected_grade_nine_rows_pass_finite_tests hImage hAdjF hYImage hRows
  refine ⟨f, F, hImage, hAdjF, ?_⟩
  intro y hyH hy9
  have hyY : y ∈ H.filter (fun z => bareDegree G z = 9) :=
    mem_filter.mpr ⟨hyH, hy9⟩
  have hyMap : y ∈ Finset.map f (rootedGradeNineLabels G f) := by
    rw [hYImage]
    exact hyY
  obtain ⟨i, hiY, hfi⟩ := Finset.mem_map.mp hyMap
  obtain ⟨S, n, hTest⟩ := hFinite i hiY
  exact ⟨i, S, n, hfi, hTest⟩

#print axioms original_rooted_grade_nines_have_finite_rows

end Erdos151.Order67
