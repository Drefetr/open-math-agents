import Order67ThirteenHighTenJointShapePrivate
import Order67ThirteenHighTenJointMixedDegreeStep

/-! Interleave checked grade and contact bounds on a fixed labelled high graph. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open IndependentIntervalAudit (rejectGradeInterval rejected_grade_of_interval)
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

inductive ShapeStep where
  | bareGrade (i : Fin 13) (cap : ℕ)
  | mixedGrade (i : Fin 13) (cap : ℕ)
  | privateNine (i : Fin 13)
  | contacts (i : Fin 13) (grade allExtras lowExtras : ℕ)

private def tightenAt (bound : Fin 13 → ℕ → ℕ) (i : Fin 13) (a value : ℕ) : Fin 13 → ℕ → ℕ :=
  Function.update bound i (Function.update (bound i) a (min (bound i a) value))

def applyShapeStep (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (s : ShapeCaps) : ShapeStep → Option ShapeCaps
  | .bareGrade i cap => (lowerBareIfRejected F s.hi i cap).map (fun hi => {s with hi})
  | .mixedGrade i cap =>
      if decide (6 ≤ cap) && rejectGradeInterval
          (fun a => anyMixedWindow F s.lo s.hi s.degree s.low i a a true) cap (s.hi i) then
        some {s with hi := Function.update s.hi i cap}
      else none
  | .privateNine i => if rejectPrivateNine F s i then some {s with hi := Function.update s.hi i 8} else none
  | .contacts i a ka kl =>
      if decide (6 ≤ a ∧ ka ≤ 4 ∧ kl ≤ 4) &&
        (rejectGradeInterval (fun j => anyMixedWindow F s.lo s.hi s.degree s.low i a j) (a + ka) 10 &&
         rejectGradeInterval (fun j => anyMixedWindow F s.lo s.hi s.degree s.low i a j true) (a + kl) 10) then
        let cap := min 13 (a + nonbareRamseyCap ka) - (if ka = 0 then 1 else 0)
        let h := (univ.filter (F.Adj i)).card
        some {s with degree := tightenAt s.degree i a cap, low := tightenAt s.low i a (min cap (a + nonbareRamseyCap kl) - h)}
      else none

private theorem valid_tighten_at {bound : Fin 13 → ℕ → ℕ} {grade value : Fin 13 → ℕ}
    {i : Fin 13} {a cap : ℕ} (hOld : ∀ j, value j ≤ bound j (grade j))
    (hNew : grade i = a → value i ≤ cap) : ∀ j, value j ≤ tightenAt bound i a cap j (grade j) := by
  intro j
  by_cases hji : j = i
  · subst j
    unfold tightenAt
    rw [Function.update_self]
    by_cases hA : grade i = a
    · rw [hA,Function.update_self]
      exact le_min (hA ▸ hOld i) (hNew hA)
    · rw [Function.update_of_ne hA]
      exact hOld i
  · simpa [tightenAt,Function.update_of_ne hji] using hOld j

variable {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {G : SimpleGraph (Fin 67)}
  {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}

theorem apply_shape_step_sound (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {s next : ShapeCaps} (h : s.Valid G H e) (step : ShapeStep)
    (hCheck : applyShapeStep F s step = some next) : next.Valid G H e := by
  cases step with
  | bareGrade i cap =>
    simp only [applyShapeStep] at hCheck
    cases hb : lowerBareIfRejected F s.hi i cap with
    | none => simp [hb] at hCheck
    | some hi =>
      simp only [hb,Option.map_some,Option.some.injEq] at hCheck
      subst next
      have ht := lowerBareIfRejected_sound ctx hAlpha hHigh hImage hAdj (fun j => (h.grades j).2) hb
      exact ⟨fun j => ⟨(h.grades j).1,ht j⟩,h.degree,h.low⟩
  | mixedGrade i cap =>
    simp only [applyShapeStep] at hCheck
    split at hCheck
    · rename_i hOK
      cases hCheck
      obtain ⟨hc,hR⟩ := Bool.and_eq_true_iff.mp hOK
      have hcap : 6 ≤ cap := of_decide_eq_true hc
      have hi : bareDegree G (e i) ≤ cap := by
        by_contra! hTooBig
        have hW := h.bare_start_mixed_window ctx hH hAlpha hHigh hImage hAdj i rfl (by omega)
        have hNo := rejected_grade_of_interval _ _ _ _ hR hTooBig (h.grades i).2
        simp_all
      refine ⟨fun j => ⟨(h.grades j).1,?_⟩,h.degree,h.low⟩
      by_cases hji : j = i
      · subst j
        simpa using hi
      · simpa [Function.update_of_ne hji] using (h.grades j).2
    · simp at hCheck
  | privateNine i =>
    simp only [applyShapeStep] at hCheck
    split at hCheck
    · rename_i hOK
      cases hCheck
      have hi := grade_le_eight_of_private_nine_check ctx hH hAlpha hImage hAdj h i hOK
      refine ⟨fun j => ⟨(h.grades j).1,?_⟩,h.degree,h.low⟩
      by_cases hji : j = i
      · subst j
        simpa using hi
      · simpa [Function.update_of_ne hji] using (h.grades j).2
    · simp at hCheck
  | contacts i a ka kl =>
    simp only [applyShapeStep] at hCheck
    split at hCheck
    · rename_i hOK
      cases hCheck
      obtain ⟨hNums,hTests⟩ := Bool.and_eq_true_iff.mp hOK
      obtain ⟨ha6,hka,hkl⟩ := of_decide_eq_true hNums
      obtain ⟨hAll,hLow⟩ := Bool.and_eq_true_iff.mp hTests
      obtain ⟨hg,hd,hl⟩ := h.on_original hImage
      have hc : (univ.filter (F.Adj i)).card = bareContacts G H (e i) := by rw [labeled_contacts hAdj univ i,hImage]
      have hNew (ha : bareDegree G (e i) = a) := degree_refinement_of_checked_mixed_intervals
        ctx hH hAlpha hHigh hImage hAdj i _ _ _ _ hg hd hl ha ha6 hka hkl
        (by simpa only [liftLabel_comp] using hAll) (by simpa only [liftLabel_comp] using hLow)
      exact ⟨h.grades,valid_tighten_at h.degree (fun ha => (hNew ha).1),
        valid_tighten_at h.low (fun ha => by simpa only [hc] using (hNew ha).2)⟩
    · simp at hCheck

def replayShapeSteps (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] :
    ShapeCaps → List ShapeStep → Option ShapeCaps
  | s,[] => some s
  | s,step :: rest => (applyShapeStep F s step).bind (fun next => replayShapeSteps F next rest)

theorem replay_shape_steps_sound (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {s final : ShapeCaps} (h : s.Valid G H e) (steps : List ShapeStep)
    (hCheck : replayShapeSteps F s steps = some final) : final.Valid G H e := by
  induction steps generalizing s with
  | nil =>
    cases Option.some.inj hCheck
    exact h
  | cons step rest ih =>
    rw [replayShapeSteps] at hCheck
    cases hs : applyShapeStep F s step with
    | none => simp [hs] at hCheck
    | some next =>
      exact ih (apply_shape_step_sound ctx hH hAlpha hHigh hImage hAdj h step hs) (by simpa [hs] using hCheck)

#print axioms apply_shape_step_sound
#print axioms replay_shape_steps_sound
end Erdos151.Order67.RankTenJoint
