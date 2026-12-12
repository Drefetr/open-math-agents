import Mathlib

/-! A kernel-evaluable interval screen, independent of graph encoding. -/
namespace Erdos151.Order67.IndependentIntervalAudit

open Finset

/-- All grades strictly above `cap` through `ceiling` have a false test. -/
def rejectGradeInterval (test : ℕ → Bool) (cap ceiling : ℕ) : Bool :=
  decide (((Icc (cap + 1) ceiling).filter (fun g => test g = true)).card = 0)

/-- A successful interval screen really rejects each grade in the interval. -/
theorem rejected_grade_of_interval (test : ℕ → Bool) (cap ceiling grade : ℕ)
    (hCheck : rejectGradeInterval test cap ceiling = true)
    (hLower : cap < grade) (hUpper : grade ≤ ceiling) : test grade = false := by
  have hZero : ((Icc (cap + 1) ceiling).filter (fun g => test g = true)).card = 0 :=
    of_decide_eq_true hCheck
  have hEmpty := Finset.card_eq_zero.mp hZero
  cases hTest : test grade with
  | false => rfl
  | true =>
    have hg : grade ∈ (Icc (cap + 1) ceiling).filter (fun g => test g = true) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hUpper⟩,hTest⟩
    rw [hEmpty] at hg
    simp at hg

/-- A complete admissibility test and a successful interval screen allow the
upper bound to be lowered. Completeness is needed only in the searched interval. -/
theorem sound_interval_grade_lowering (test : ℕ → Bool) (admissible : ℕ → Prop)
    (cap ceiling grade : ℕ) (hGrade : admissible grade) (hUpper : grade ≤ ceiling)
    (hComplete : ∀ g, cap < g → g ≤ ceiling → admissible g → test g = true)
    (hCheck : rejectGradeInterval test cap ceiling = true) : grade ≤ cap := by
  by_contra hNot
  have hLower : cap < grade := by omega
  have hYes := hComplete grade hLower hUpper hGrade
  have hNo := rejected_grade_of_interval test cap ceiling grade hCheck hLower hUpper
  simp_all

/-- A successful scan of a larger interval also proves a contained scan. -/
theorem reject_subinterval (test : ℕ → Bool) (cap ceiling cap' ceiling' : ℕ)
    (hCheck : rejectGradeInterval test cap ceiling = true)
    (hCap : cap ≤ cap') (hCeiling : ceiling' ≤ ceiling) :
    rejectGradeInterval test cap' ceiling' = true := by
  unfold rejectGradeInterval
  apply decide_eq_true
  apply Finset.card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro grade hg
  obtain ⟨hIn,hYes⟩ := mem_filter.mp hg
  obtain ⟨hLow,hHigh⟩ := mem_Icc.mp hIn
  have hNo := rejected_grade_of_interval test cap ceiling grade hCheck (by omega) (by omega)
  simp_all

example : rejectGradeInterval (fun g => decide (g = 7)) 7 10 = true := by decide
example : rejectGradeInterval (fun g => decide (g = 9)) 7 10 = false := by decide
example : rejectGradeInterval (fun g => decide (g = 9)) 10 7 = true := by decide

#print axioms rejected_grade_of_interval
#print axioms sound_interval_grade_lowering
#print axioms reject_subinterval
end Erdos151.Order67.IndependentIntervalAudit
