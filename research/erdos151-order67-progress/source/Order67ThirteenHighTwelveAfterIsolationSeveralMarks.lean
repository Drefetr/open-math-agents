import Order67ThirteenHighTwelveAfterIsolationThreeMarks
import Order67ThirteenHighTwelveAfterIsolationEquality
import Order67ThirteenHighTwelveAfterIsolation

/-! With at least three isolated marks the remaining high grades obey the tradeoff. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open LocalEndpoint (gen03_isolated_high_grade_restriction gen03_isolated_no_eleven_five
  gen03_isolated_grade_equality_boundary)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

theorem several_marks_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : 3 ≤ (H.filter fun u => spokes G H u = 8).card)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) : False := by
  have hTight (y : Fin 67) (hyH : y ∈ H) (_ : spokes G H y ≠ 8)
      (he : bareDegree G y = 9 + (7 - spokes G H y)) : spokes G H y = 6 ∨ spokes G H y = 7 := by
    rcases gen03_isolated_grade_equality_boundary ctx hH hAlpha hP (by omega) hIso hGrade hyH he with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  by_cases h3 : (H.filter fun u => spokes G H u = 8).card = 3
  · exact three_marks_no_ten_six ctx hH hAlpha hP hIso h3 hGrade hTight hxH hx10 hx6
  · exact four_or_more_marks_no_ten_six ctx hH hAlpha hP hIso (by omega) hGrade hTight hxH hx10 hx6

theorem several_marks_conclusion
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : 3 ≤ (H.filter fun u => spokes G H u = 8).card)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hMeet : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ∃ l ∈ lows H, Bare G u l ∧ G.Adj v l) :
    Conclusion G H := by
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
  · intro x hxH hb hc
    exact gen03_isolated_no_eleven_five ctx hH hAlpha hP (by omega) hIso hGrade hxH hb hc
  · intro x hxH hb hc
    exact several_marks_no_ten_six ctx hH hAlpha hP hCount hIso hGrade hxH hb hc

#print axioms several_marks_no_ten_six
#print axioms several_marks_conclusion
end Erdos151.Order67.AfterIsolation
