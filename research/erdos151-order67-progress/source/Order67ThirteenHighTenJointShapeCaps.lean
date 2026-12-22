import Order67ThirteenHighTenJointMaximumCheck
import Order67ThirteenHighTenJointBareCheck
import Order67ThirteenHighTenJointMixedCheck

/-! Grade and contact bounds indexed by the thirteen labels of a catalogue shape. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open IndependentIntervalAudit (rejectGradeInterval rejected_grade_of_interval)
open scoped Classical

structure ShapeCaps where
  lo : Fin 13 → ℕ
  hi : Fin 13 → ℕ
  degree : Fin 13 → ℕ → ℕ
  low : Fin 13 → ℕ → ℕ

def initialShapeCaps (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] : ShapeCaps :=
  let degreeCap (a : ℕ) := if a = 10 then 9 else if a = 9 then 11 else 13
  ⟨fun i => max 6 (univ.filter (F.Adj i)).card, initialGradeCeiling F,
    fun _ => degreeCap, fun i a => degreeCap a - (univ.filter (F.Adj i)).card⟩

structure ShapeCaps.Valid (s : ShapeCaps) (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (e : Fin 13 ↪ Fin 67) : Prop where
  grades : ∀ i, s.lo i ≤ bareDegree G (e i) ∧ bareDegree G (e i) ≤ s.hi i
  degree : ∀ i, G.degree (e i) - purity G (e i) ≤ s.degree i (bareDegree G (e i))
  low : ∀ i, ordinaryContacts G (lows H) (e i) - purity G (e i) ≤ s.low i (bareDegree G (e i))

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
  {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}

theorem initial_shape_caps_valid (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hImage : univ.map e = H) (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) :
    (initialShapeCaps F).Valid G H e := by
  have heH (i : Fin 13) : e i ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hc (i : Fin 13) : (univ.filter (F.Adj i)).card = bareContacts G H (e i) := by
    rw [labeled_contacts hAdj univ i,hImage]
  constructor
  · intro i
    obtain ⟨hB,_,_,_,_⟩ := initial_high_caps ctx hH hAlpha (heH i)
    exact ⟨max_le (hHigh _ (heH i)) ((hc i).symm ▸ hB),labeled_initial_grade_ceiling ctx hH hAlpha hImage hAdj i⟩
  · intro i
    exact (initial_high_caps ctx hH hAlpha (heH i)).2.2.2.1
  · intro i
    simpa only [initialShapeCaps,hc i] using (initial_high_caps ctx hH hAlpha (heH i)).2.2.2.2

noncomputable def liftLabel {α : Type*} (e : Fin 13 ↪ Fin 67) (v : Fin 13 → α) : Fin 67 → α :=
  v ∘ Function.invFun e

@[simp] theorem liftLabel_comp {α : Type*} (e : Fin 13 ↪ Fin 67) (v : Fin 13 → α) :
    liftLabel e v ∘ e = v := funext (fun i => congrArg v (Function.leftInverse_invFun e.injective i))

theorem ShapeCaps.Valid.on_original {s : ShapeCaps} (h : s.Valid G H e) (hImage : univ.map e = H) :
    (∀ y ∈ H, liftLabel e s.lo y ≤ bareDegree G y ∧ bareDegree G y ≤ liftLabel e s.hi y) ∧
    (∀ y ∈ H, G.degree y - purity G y ≤ liftLabel e s.degree y (bareDegree G y)) ∧
    (∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ liftLabel e s.low y (bareDegree G y)) := by
  refine ⟨?_,?_,?_⟩ <;> intro y hy <;> rw [← hImage] at hy <;>
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy <;>
    simp only [liftLabel,Function.comp_apply,Function.leftInverse_invFun e.injective i]
  · exact h.grades i
  · exact h.degree i
  · exact h.low i

theorem ShapeCaps.Valid.maximum_window {s : ShapeCaps} (h : s.Valid G H e)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : univ.map e = H) (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) :
    anyMaximumWindow F s.lo s.hi s.degree s.low = true := by
  obtain ⟨hg,hd,hl⟩ := h.on_original hImage
  simpa only [liftLabel_comp] using any_maximum_window_true_of_original ctx hH hAlpha hHigh hImage hAdj _ _ _ _ hg hd hl

theorem ShapeCaps.Valid.bare_start_mixed_window {s : ShapeCaps} (h : s.Valid G H e)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : univ.map e = H) (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) (i : Fin 13)
    {a : ℕ} (ha : bareDegree G (e i) = a) (ha7 : 7 ≤ a) :
    anyMixedWindow F s.lo s.hi s.degree s.low i a a true = true := by
  obtain ⟨hg,hd,hl⟩ := h.on_original hImage
  have hW := mixed_window_of_actual_start (K := ∅) ctx hH hAlpha hHigh hImage hAdj i
    (by simp) (by simp) (by simpa [ha] using ha7) _ _ _ _ hg hd hl true (by simp)
  apply anyMixedWindow_complete F _ _ _ _ i a a true
  simpa only [liftLabel_comp,ha,card_empty,add_zero] using hW

#print axioms initial_shape_caps_valid
#print axioms ShapeCaps.Valid.maximum_window
#print axioms ShapeCaps.Valid.bare_start_mixed_window
end Erdos151.Order67.RankTenJoint
