import Order67ThirteenHighTenJointMixedDegreeStep

/-! Checked updates of grade-dependent ordinary-degree ceilings. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open IndependentIntervalAudit (rejectGradeInterval)
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

def tightenGradeCap (bound : Fin 67 → ℕ → ℕ) (x : Fin 67) (a cap : ℕ) : Fin 67 → ℕ → ℕ :=
  Function.update bound x (Function.update (bound x) a (min (bound x a) cap))

private theorem tighten_grade_cap_sound {H : Finset (Fin 67)} {bound : Fin 67 → ℕ → ℕ}
    {grade value : Fin 67 → ℕ} {x : Fin 67} {a cap : ℕ}
    (hOld : ∀ y ∈ H, value y ≤ bound y (grade y)) (hNew : grade x = a → value x ≤ cap) :
    ∀ y ∈ H, value y ≤ tightenGradeCap bound x a cap y (grade y) := by
  intro y hy
  by_cases hxy : y = x
  · subst y
    unfold tightenGradeCap
    rw [Function.update_self]
    by_cases hGrade : grade x = a
    · rw [hGrade,Function.update_self]
      exact le_min (hGrade ▸ hOld x hy) (hNew hGrade)
    · rw [Function.update_of_ne hGrade]
      exact hOld x hy
  · unfold tightenGradeCap
    rw [Function.update_of_ne hxy]
    exact hOld y hy

def checkMixedDegreeStep (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (e : Fin 13 ↪ Fin 67)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ) (i : Fin 13) (a ka kl : ℕ) :
    Option ((Fin 67 → ℕ → ℕ) × (Fin 67 → ℕ → ℕ)) :=
  if decide (6 ≤ a ∧ ka ≤ 4 ∧ kl ≤ 4) &&
      (rejectGradeInterval (fun j => anyMixedWindow F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j) (a + ka) 10 &&
      rejectGradeInterval (fun j => anyMixedWindow F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j true) (a + kl) 10) then
    let cap := min 13 (a + nonbareRamseyCap ka) - (if ka = 0 then 1 else 0)
    let h := (univ.filter (F.Adj i)).card
    some (tightenGradeCap d (e i) a cap, tightenGradeCap l (e i) a (min cap (a + nonbareRamseyCap kl) - h))
  else none

theorem check_mixed_degree_step_sound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w))
    (lo hi : Fin 67 → ℕ) {d l dNew lNew : Fin 67 → ℕ → ℕ}
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    {i : Fin 13} {a ka kl : ℕ} (hCheck : checkMixedDegreeStep F e lo hi d l i a ka kl = some (dNew,lNew)) :
    (∀ y ∈ H, G.degree y - purity G y ≤ dNew y (bareDegree G y)) ∧
      (∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ lNew y (bareDegree G y)) := by
  unfold checkMixedDegreeStep at hCheck
  split at hCheck
  · rename_i hGood
    cases hCheck
    obtain ⟨hTests,hScreen⟩ := Bool.and_eq_true_iff.mp hGood
    obtain ⟨ha6,hka,hkl⟩ := of_decide_eq_true hTests
    obtain ⟨hAllCheck,hLowCheck⟩ := Bool.and_eq_true_iff.mp hScreen
    have hNew (ha : bareDegree G (e i) = a) :=
      degree_refinement_of_checked_mixed_intervals ctx hH hAlpha hHigh hImage hAdj i
        lo hi d l hGrades hDegree hLow ha ha6 hka hkl hAllCheck hLowCheck
    have hContact : (univ.filter (F.Adj i)).card = bareContacts G H (e i) := by
      rw [labeled_contacts hAdj univ i,hImage]
    exact ⟨tighten_grade_cap_sound hDegree (fun ha => (hNew ha).1),
      tighten_grade_cap_sound hLow (fun ha => by simpa only [hContact] using (hNew ha).2)⟩
  · simp at hCheck

#print axioms check_mixed_degree_step_sound

def replayMixedDegreeSteps (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (e : Fin 13 ↪ Fin 67) (lo hi : Fin 67 → ℕ) :
    (Fin 67 → ℕ → ℕ) → (Fin 67 → ℕ → ℕ) → List (Fin 13 × ℕ × ℕ × ℕ) →
      Option ((Fin 67 → ℕ → ℕ) × (Fin 67 → ℕ → ℕ))
  | d,l,[] => some (d,l)
  | d,l,(i,a,ka,kl) :: rest =>
      (checkMixedDegreeStep F e lo hi d l i a ka kl).bind (fun next => replayMixedDegreeSteps F e lo hi next.1 next.2 rest)

theorem replay_mixed_degree_steps_sound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w))
    (lo hi : Fin 67 → ℕ) {d l dFinal lFinal : Fin 67 → ℕ → ℕ}
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    (steps : List (Fin 13 × ℕ × ℕ × ℕ))
    (hCheck : replayMixedDegreeSteps F e lo hi d l steps = some (dFinal,lFinal)) :
    (∀ y ∈ H, G.degree y - purity G y ≤ dFinal y (bareDegree G y)) ∧
      (∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ lFinal y (bareDegree G y)) := by
  induction steps generalizing d l with
  | nil =>
      have he : (d,l) = (dFinal,lFinal) := Option.some.inj hCheck
      cases he
      exact ⟨hDegree,hLow⟩
  | cons step rest ih =>
      obtain ⟨i,a,ka,kl⟩ := step
      rw [replayMixedDegreeSteps] at hCheck
      cases hStep : checkMixedDegreeStep F e lo hi d l i a ka kl with
      | none => simp [hStep] at hCheck
      | some next =>
          obtain ⟨dNext,lNext⟩ := next
          obtain ⟨hd,hl⟩ := check_mixed_degree_step_sound ctx hH hAlpha hHigh hImage hAdj lo hi hGrades hDegree hLow hStep
          exact ih hd hl (by simpa [hStep] using hCheck)

#print axioms replay_mixed_degree_steps_sound
end Erdos151.Order67.RankTenJoint
