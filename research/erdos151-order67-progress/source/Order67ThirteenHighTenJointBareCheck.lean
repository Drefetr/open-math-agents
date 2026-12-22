import Order67ThirteenHighTenJointCapLowering
import Order67ThirteenHighTenJointGradeInterval
import Order67ThirteenHighTenJointDegreeRefinement
import Order67TriangleFreeAtlasFiniteCheck

/-! Kernel-evaluable screen for the necessary bare-row window. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph

private def bareWindowAt (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (ceiling : Fin 13 → ℕ) (i : Fin 13) (a n u f : ℕ) (S : Finset (Fin 13)) : Prop :=
  let t := (S.filter (F.Adj i)).card
  let E := ∑ y ∈ univ \ S, ((S.filter (F.Adj y)).card - 2)
  i ∉ S ∧ n = a + u ∧ (univ.filter (F.Adj i)).card ≤ t + u ∧ S.card ≤ t + 2 * u ∧
    f + E + ((a - u) - max 2 t) ≤ ∑ y ∈ S, (ceiling y - 5)

private instance (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (ceiling : Fin 13 → ℕ)
    (i : Fin 13) (a n u f : ℕ) (S : Finset (Fin 13)) : Decidable (bareWindowAt F ceiling i a n u f S) := by
  unfold bareWindowAt
  infer_instance

def bareWindowAtCheck (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (ceiling : Fin 13 → ℕ)
    (i : Fin 13) (a n f : ℕ) (S : Finset (Fin 13)) : Bool :=
  decide (bareWindowAt F ceiling i a n (n - a) f S) && atlasIndependentCheck F S

def anyBareWindow (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (ceiling : Fin 13 → ℕ)
    (i : Fin 13) (a : ℕ) : Bool :=
  (atlasListSubsets (List.finRange 13)).any (fun S =>
    bareWindowAtCheck F ceiling i a 9 7 S || bareWindowAtCheck F ceiling i a 10 13 S)

theorem anyBareWindow_complete (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (ceiling : Fin 13 → ℕ) (i : Fin 13) (a : ℕ) (h : BareWindow F ceiling i a) :
    anyBareWindow F ceiling i a = true := by
  obtain ⟨S,n,u,f,hS,hi,hCase,hSize,hCross,hWidth,hRaw⟩ := h
  have hu : n - a = u := by omega
  have hAt : bareWindowAt F ceiling i a n (n - a) f S := by
    rw [hu]
    exact ⟨hi,hSize,hCross,hWidth,hRaw⟩
  have hCheck : bareWindowAtCheck F ceiling i a n f S = true := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hAt,(atlasIndependentCheck_true_iff F S).mpr hS⟩
  apply List.any_eq_true.mpr
  refine ⟨S,atlasFinset_mem_listSubsets S,?_⟩
  rcases hCase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [hCheck]
  · simp [hCheck]

theorem no_bare_window_of_check_false (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (ceiling : Fin 13 → ℕ) (i : Fin 13) (a : ℕ) (h : anyBareWindow F ceiling i a = false) :
    ¬ BareWindow F ceiling i a := by
  intro hw
  exact Bool.false_ne_true (h.symm.trans (anyBareWindow_complete F ceiling i a hw))

#print axioms anyBareWindow_complete
#print axioms no_bare_window_of_check_false

open IndependentIntervalAudit (rejectGradeInterval rejected_grade_of_interval)

def lowerBareIfRejected (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (ceiling : Fin 13 → ℕ) (i : Fin 13) (a : ℕ) : Option (Fin 13 → ℕ) :=
  if decide (6 ≤ a) && rejectGradeInterval (anyBareWindow F ceiling i) a (ceiling i) then
    some (Function.update ceiling i a)
  else none

theorem lowerBareIfRejected_sound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {ceiling next : Fin 13 → ℕ} (hCeiling : ∀ i, bareDegree G (e i) ≤ ceiling i)
    {i : Fin 13} {a : ℕ} (hCheck : lowerBareIfRejected F ceiling i a = some next) :
    ∀ j, bareDegree G (e j) ≤ next j := by
  unfold lowerBareIfRejected at hCheck
  split at hCheck
  · rename_i hGood
    cases hCheck
    obtain ⟨ha,hInterval⟩ := Bool.and_eq_true_iff.mp hGood
    apply sound_bare_grade_lowering ctx hAlpha hHigh hImage hAdj hCeiling i (of_decide_eq_true ha)
    intro b hb hab
    exact no_bare_window_of_check_false F ceiling i b
      (rejected_grade_of_interval _ _ _ _ hInterval hb hab)
  · simp at hCheck

def replayBareLowerings (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] :
    (Fin 13 → ℕ) → List (Fin 13 × ℕ) → Option (Fin 13 → ℕ)
  | ceiling, [] => some ceiling
  | ceiling, (i,a) :: rest => (lowerBareIfRejected F ceiling i a).bind (fun next => replayBareLowerings F next rest)

theorem replayBareLowerings_sound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {ceiling final : Fin 13 → ℕ} (hCeiling : ∀ i, bareDegree G (e i) ≤ ceiling i)
    (steps : List (Fin 13 × ℕ)) (hCheck : replayBareLowerings F ceiling steps = some final) :
    ∀ j, bareDegree G (e j) ≤ final j := by
  induction steps generalizing ceiling with
  | nil =>
      have h : ceiling = final := Option.some.inj hCheck
      simpa [← h] using hCeiling
  | cons step rest ih =>
      obtain ⟨i,a⟩ := step
      rw [replayBareLowerings] at hCheck
      cases hLower : lowerBareIfRejected F ceiling i a with
      | none => simp [hLower] at hCheck
      | some next =>
          have hNext := lowerBareIfRejected_sound ctx hAlpha hHigh hImage hAdj hCeiling hLower
          exact ih hNext (by simpa [hLower] using hCheck)

#print axioms lowerBareIfRejected_sound
#print axioms replayBareLowerings_sound

def initialGradeCeiling (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (i : Fin 13) : ℕ :=
  let h := (univ.filter (F.Adj i)).card
  if 5 ≤ h then 10 else min 9 (h + 7)

theorem labeled_initial_grade_ceiling {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) (i : Fin 13) :
    bareDegree G (e i) ≤ initialGradeCeiling F i := by
  have hi : e i ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨_,hTop,hSmall,_,_⟩ := initial_high_caps ctx hH hAlpha hi
  unfold initialGradeCeiling
  rw [labeled_contacts hAdj univ i,hImage]
  change bareDegree G (e i) ≤ (if 5 ≤ bareContacts G H (e i) then 10 else min 9 (bareContacts G H (e i) + 7))
  split
  · exact hTop.trans (min_le_left _ _)
  · exact le_min (hSmall (by omega)) (hTop.trans (min_le_right _ _))

theorem grade_le_eight_of_bare_replay {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {final : Fin 13 → ℕ} (steps : List (Fin 13 × ℕ))
    (hCheck : replayBareLowerings F (initialGradeCeiling F) steps = some final)
    (hCap : ∀ i, final i ≤ 8) : ∀ y ∈ H, bareDegree G y ≤ 8 := by
  have hg := replayBareLowerings_sound ctx hAlpha hHigh hImage hAdj
    (labeled_initial_grade_ceiling ctx hH hAlpha hImage hAdj) steps hCheck
  intro y hy
  rw [← hImage] at hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hy
  exact (hg i).trans (hCap i)

#print axioms labeled_initial_grade_ceiling
#print axioms grade_le_eight_of_bare_replay
end Erdos151.Order67.RankTenJoint
