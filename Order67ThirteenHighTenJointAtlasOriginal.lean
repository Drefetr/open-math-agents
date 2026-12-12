import Order67ThirteenHighTenJointBareCheck

/-! A checked atlas and its bare-window rejection certificates apply to the original graph. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_grade_le_eight_of_atlas_bare_replay {ι : Type}
    (atlas : ι → SimpleGraph (Fin 13)) [∀ i, DecidableRel (atlas i).Adj]
    (hCover : ∀ F : SimpleGraph (Fin 13), AtlasTriangleFree F → ∃ i, Nonempty (F ≃g atlas i))
    (hReject : ∀ i, ∃ steps final,
      replayBareLowerings (atlas i) (initialGradeCeiling (atlas i)) steps = some final ∧ ∀ j, final j ≤ 8)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 10) :
    ∀ x, bareDegree G x ≤ 8 := by
  let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
  have hH : H.card = 13 := hCount
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hb
    exact hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (x : Fin 67) (_ : x ∈ H) : spokes G H x ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow x
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have hHigh (x : Fin 67) (hx : x ∈ H) : 5 ≤ bareDegree G x := by
    have hh := (mem_filter.mp hx).2
    omega
  obtain ⟨i,e,hImage,hAdj⟩ := HighCut.label_bare_cut hH atlas hCover
  obtain ⟨steps,final,hCheck,hCap⟩ := hReject i
  have hGrade := grade_le_eight_of_bare_replay ctx hH hAlpha hHigh hImage hAdj steps hCheck hCap
  intro x
  by_cases hx : x ∈ H
  · exact hGrade x hx
  · exact (hLow x hx).trans (by decide)

#print axioms original_grade_le_eight_of_atlas_bare_replay
end Erdos151.Order67.RankTenJoint
