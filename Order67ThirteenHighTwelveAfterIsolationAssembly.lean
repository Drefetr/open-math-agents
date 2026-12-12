import Order67ThirteenHighTwelveAfterIsolationOneMark
import Order67ThirteenHighTwelveAfterIsolationSeveralMarks
import Order67ThirteenHighTwelveMarkedIsolation
import Order67ThirteenHighTwelveMarkedRowsDominate

/-! Assemble positive-mark isolation from the pointwise cap and the two-mark exclusion. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open LocalEndpoint (gen03_marks_bare_isolated gen03_isolated_mark_rows_dominate_highs
  gen03_isolated_high_grade_restriction gen03_isolated_no_eleven_five gen03_isolated_grade_equality_boundary)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

def PointwiseBound : Prop :=
  ∀ {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)},
    ManyHigh.Context G H → H.card = 13 → G.indepNum = 12 → eightTenHighs G H = ∅ →
    (H.filter fun u => spokes G H u = 8).card ≤ 5 →
    ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u)

def TwoMarkBoundary : Prop :=
  ∀ {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)},
    ManyHigh.Context G H → H.card = 13 → G.indepNum = 12 → eightTenHighs G H = ∅ →
    (H.filter fun u => spokes G H u = 8).card = 2 →
    (∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0) →
    (∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u)) →
    (∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7) →
    ∀ x ∈ H, bareDegree G x = 10 → spokes G H x = 6 → False

theorem goal_of_pointwise_and_two_marks (hPoint : PointwiseBound) (hTwo : TwoMarkBoundary) : Goal := by
  intro G H ctx hH hAlpha hP hPos hTop
  have hGrade := hPoint ctx hH hAlpha hP hTop
  have hIso := gen03_marks_bare_isolated ctx hH hAlpha hP hTop hGrade
  have hMeet (u : Fin 67) (hu : u ∈ H) (hu8 : spokes G H u = 8) (v : Fin 67) (hv : v ∈ H) :
      ∃ l ∈ lows H, Bare G u l ∧ G.Adj v l := by
    obtain ⟨l,hl,hvl⟩ := gen03_isolated_mark_rows_dominate_highs ctx hH hAlpha hP hTop hIso hGrade hu hu8 hv
    exact ⟨l,(mem_filter.mp hl).1,(mem_filter.mp hl).2,hvl⟩
  have hTight (u : Fin 67) (hu : u ∈ H) (_ : spokes G H u ≠ 8)
      (he : bareDegree G u = 9 + (7 - spokes G H u)) : spokes G H u = 6 ∨ spokes G H u = 7 := by
    rcases gen03_isolated_grade_equality_boundary ctx hH hAlpha hP hPos hIso hGrade hu he with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  refine conclusion_of_boundary_exclusions (G := G) (H := H) ?_ hMeet ?_ hGrade ?_ ?_
  · intro u hu hu8 v hv huv
    obtain ⟨l,_,hul,hvl⟩ := hMeet u hu hu8 v hv
    exact hul.2 ⟨v,huv.symm,hvl⟩
  · intro x hxH
    have hB := (bare_degree_le_independence_number G x).trans_eq hAlpha
    by_contra! hn
    have hb : bareDegree G x = 12 := by omega
    have hm := (gen03_isolated_high_grade_restriction ctx hH hAlpha hP hIso hxH (by omega)).1 hb
    omega
  · intro x hxH h11 h5
    exact gen03_isolated_no_eleven_five ctx hH hAlpha hP hPos hIso hGrade hxH h11 h5
  · intro x hxH h10 h6
    let m := (H.filter fun u => spokes G H u = 8).card
    change 1 ≤ m at hPos
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h1 | h2 | h3
    · exact one_mark_no_ten_six ctx hH hAlpha hIso h1 hGrade hTight hxH h10 h6
    · exact hTwo ctx hH hAlpha hP h2 hIso hGrade hTight x hxH h10 h6
    · exact several_marks_no_ten_six ctx hH hAlpha hP h3 hIso hGrade hxH h10 h6

#print axioms goal_of_pointwise_and_two_marks
end Erdos151.Order67.AfterIsolation
