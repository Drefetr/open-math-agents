import Order67ThirteenHighTenJointShapeSteps
import Order67ThirteenHighTenJointAtlasOriginal

/-! Consume labelled grade and contact updates in the original order-67 graph. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def checkGradeEightShape (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (steps : List ShapeStep) : Bool :=
  match replayShapeSteps F (initialShapeCaps F) steps with
  | none => false
  | some s => decide ((∀ i, s.hi i ≤ 8) ∨ (∃ i, s.hi i < s.lo i)) ||
      !anyMaximumWindow F s.lo s.hi s.degree s.low

theorem grade_eight_of_checked_shape {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (steps : List ShapeStep) (hCheck : checkGradeEightShape F steps = true) :
    ∀ y ∈ H, bareDegree G y ≤ 8 := by
  have hFive (y : Fin 67) (hy : y ∈ H) : 5 ≤ bareDegree G y := (by decide : 5 ≤ 6).trans (hHigh y hy)
  unfold checkGradeEightShape at hCheck
  cases hs : replayShapeSteps F (initialShapeCaps F) steps with
  | none => simp [hs] at hCheck
  | some s =>
    have h := replay_shape_steps_sound ctx hH hAlpha hFive hImage hAdj
      (initial_shape_caps_valid ctx hH hAlpha hHigh hImage hAdj) steps hs
    have hMax := h.maximum_window ctx hH hAlpha hFive hImage hAdj
    simp only [hs,hMax,Bool.not_true,Bool.or_false,decide_eq_true_eq] at hCheck
    rcases hCheck with hCap | ⟨i,hi⟩
    · intro y hy
      rw [← hImage] at hy
      obtain ⟨j,_,rfl⟩ := mem_map.mp hy
      exact (h.grades j).2.trans (hCap j)
    · have hg := h.grades i
      omega

theorem original_grade_le_eight_of_atlas_joint_replay {ι : Type}
    (atlas : ι → SimpleGraph (Fin 13)) [∀ i, DecidableRel (atlas i).Adj]
    (hCover : ∀ F : SimpleGraph (Fin 13), AtlasTriangleFree F → ∃ i, Nonempty (F ≃g atlas i))
    (hCheck : ∀ i, ∃ steps, checkGradeEightShape (atlas i) steps = true)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10) : ∀ x, bareDegree G x ≤ 8 := by
  let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
  have hH : H.card = 13 := hCount
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hb
    exact hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (x : Fin 67) (_ : x ∈ H) : spokes G H x ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow x
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  obtain ⟨i,e,hImage,hAdj⟩ := HighCut.label_bare_cut hH atlas hCover
  obtain ⟨steps,hR⟩ := hCheck i
  have hCap := grade_eight_of_checked_shape ctx hH hAlpha (fun y hy => (mem_filter.mp hy).2) hImage hAdj steps hR
  intro x
  by_cases hx : x ∈ H
  · exact hCap x hx
  · exact (hLow x hx).trans (by decide)

#print axioms grade_eight_of_checked_shape
#print axioms original_grade_le_eight_of_atlas_joint_replay
end Erdos151.Order67.RankTenJoint
