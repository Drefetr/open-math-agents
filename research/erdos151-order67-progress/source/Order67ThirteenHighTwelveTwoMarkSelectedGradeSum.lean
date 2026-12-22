import Order67ThirteenHighTwelveLocalEndpoint

/-! The two hubs, two marks and one cycle high have grade sum at most 45. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem two_hubs_two_marks_one_high_grade_sum
    {G : SimpleGraph (Fin 67)} {S A M : Finset (Fin 67)} {v w : Fin 67}
    (hParts : S.erase v = (A ∪ M) ∪ {w})
    (hAM : Disjoint A M) (hw : w ∉ A ∪ M)
    (hA2 : A.card = 2) (hM2 : M.card = 2)
    (hAcap : ∀ z ∈ A, bareDegree G z ≤ 10)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hwcap : bareDegree G w ≤ 9) :
    (∑ z ∈ S.erase v, bareDegree G z) ≤ 45 := by
  have ha := sum_le_sum hAcap
  have hm := sum_le_sum hMcap
  simp only [sum_const,smul_eq_mul] at ha hm
  have hwDis : Disjoint (A ∪ M) {w} := by
    apply Finset.disjoint_left.mpr
    intro z hz hzW
    have hzEq : z = w := mem_singleton.mp hzW
    exact hw (hzEq ▸ hz)
  rw [hParts, sum_union hwDis, sum_union hAM, sum_singleton]
  omega

#print axioms two_hubs_two_marks_one_high_grade_sum
end Erdos151.Order67.AfterIsolation
