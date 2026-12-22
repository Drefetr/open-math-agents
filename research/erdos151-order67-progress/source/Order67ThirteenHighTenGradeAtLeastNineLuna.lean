import Order67ThirteenHighTenGradeEightPureFromThirdRowLuna
import Order67ThirteenHighTenLowDegreeRowsOriginal

/-! The original thirteen-high graph must contain a high of bare grade at least nine. -/

namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open RankTenJoint (purity)
open scoped Classical

/-- With thirteen highs at independence ten, the maximum high bare grade is at
least nine. The fourth-row inequalities follow from actual grade-eight purity. -/
theorem thirteen_high_rank_ten_has_grade_at_least_nine
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hCount : highCount G = 13) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) : ∃ x, 9 ≤ bareDegree G x := by
  let H : Finset (Fin 67) := univ.filter (fun y => 6 ≤ bareDegree G y)
  have hH : H.card = 13 := hCount
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hSp (y : Fin 67) (hy : y ∈ H) : spokes G H y ≤ 8 :=
    bare_low_spokes_le_eight hG hNo14 hLow y
  let ctx : ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSp⟩
  by_contra hNoNine
  have hHi (y : Fin 67) (hy : y ∈ H) : bareDegree G y ≤ 8 := by
    by_contra! hh
    exact hNoNine ⟨y, hh⟩
  have hGrades (y : Fin 67) (hy : y ∈ H) :
      5 ≤ bareDegree G y ∧ bareDegree G y ≤ 8 := by
    exact ⟨by have := (mem_filter.mp hy).2; omega, hHi y hy⟩
  have hInitial := actual_initial_profile ctx hH hAlpha
    (fun y hy => by have := (mem_filter.mp hy).2; omega) hHi
  have h86 (y : Fin 67) (hy : y ∈ H) (hb : bareDegree G y = 8) :
      spokes G H y ≤ 5 :=
    grade_eight_spokes_le_five_of_actual_caps ctx hH hAlpha
      (fun z hz => by have := (mem_filter.mp hz).2; omega) hHi hy hb
  have hRows (y : Fin 67) (hy : y ∈ H) :
      6 * bareDegree G y + spokes G H y + 2 * ordinaryContacts G (lows H) y ≤
          61 + 2 * purity G y ∧
        5 * bareDegree G y + G.degree y ≤ 47 + purity G y := by
    have hInit := hInitial y hy
    have h8 (hb : bareDegree G y = 8) :
        G.degree y = 8 ∧ ordinaryContacts G (lows H) y = spokes G H y ∧ 1 ≤ purity G y := by
      have hPure := actual_grade_eight_pure ctx hH hAlpha
        (fun z hz => by have := (mem_filter.mp hz).2; omega) hHi hy hb
      have hpure : PureAt G y := by
        by_contra hNot
        simp [purity, hNot] at hPure
      have hDeg := pure_vertex_degree_eq_bare_degree hpure
      have hContacts := pure_low_contacts_eq_spokes (H := H) hpure
      exact ⟨hDeg.trans hb, hContacts, hPure⟩
    have h7 (hb : bareDegree G y = 7) : G.degree y ≤ 12 :=
      grade_seven_ordinary_degree_le_twelve ctx hH hAlpha
        (fun z hz => by have := (mem_filter.mp hz).2; omega) hHi hy hb
    exact fourth_row hInit (h86 y hy) h8 h7
  exact RankTenJoint.grade_eight_impossible_of_vertex_bounds ctx hH hAlpha
    hGrades (fun y hy => (hRows y hy).1) (fun y hy => (hRows y hy).2)

#print axioms thirteen_high_rank_ten_has_grade_at_least_nine
end Erdos151.Order67.RankTenLowDegreeLuna
