import Order67ThirteenHighTwelveTwoMarkBareNineGradePropagation
import Order67ThirteenHighTwelveTwoMarkSelectedGradeSum

/-! A physical two-hub/two-mark endpoint propagates grade to old high spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_eleven_two_hubs_two_marks_propagation
    {G : SimpleGraph (Fin 67)} {H A M : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H (bareRow G u))
    (hu : u ∈ H) (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hn : e.J.card = 11) (hw : e.width = 6)
    (hAM : Disjoint A M) (hA2 : A.card = 2) (hM2 : M.card = 2)
    (hAcap : ∀ z ∈ A, bareDegree G z ≤ 10)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hParts : ∀ v ∈ bareRow G u ∩ H, ∃ w,
      (e.J ∩ H).erase v = (A ∪ M) ∪ {w} ∧
      w ∉ A ∪ M ∧ bareDegree G w ≤ 9) :
    ∀ v ∈ bareRow G u ∩ H, 9 ≤ bareDegree G v := by
  apply bare_nine_eleven_propagates_old_high_grade ctx e hu hu7 hu9 hn hw
  intro v hv
  obtain ⟨w,hEq,hwOut,hwCap⟩ := hParts v hv
  exact two_hubs_two_marks_one_high_grade_sum hEq hAM hwOut hA2 hM2 hAcap hMcap hwCap

#print axioms bare_nine_eleven_two_hubs_two_marks_propagation
end Erdos151.Order67.AfterIsolation
