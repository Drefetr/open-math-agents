import Order67TriangleFreeAtlasEightComplete
import Mathlib.Tactic

namespace Erdos151.Order67

open Finset SimpleGraph

private def fiveNeighborCount (B : SimpleGraph (Fin 5)) [DecidableRel B.Adj]
    (v : Fin 5) : Nat := (Finset.univ.filter (fun w => B.Adj v w)).card

def FiveHubSimpleProfile (B : SimpleGraph (Fin 5)) [DecidableRel B.Adj] : Prop :=
  (∀ v, 1 ≤ fiveNeighborCount B v ∧ fiveNeighborCount B v ≤ 2) ∧
  (∀ v, ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
    ¬ B.Adj a b ∧ ¬ B.Adj a c ∧ ¬ B.Adj b c)

private instance (B : SimpleGraph (Fin 5)) [DecidableRel B.Adj] :
    Decidable (FiveHubSimpleProfile B) := by
  unfold FiveHubSimpleProfile
  infer_instance

private def fiveShape (i : Fin 14) : SimpleGraph (Fin 5) :=
  atlasGraphOfRows (atlasLevel5Rows[i.val]?.getD #[])

private instance fiveShapeDecidable (i : Fin 14) : DecidableRel (fiveShape i).Adj := by
  unfold fiveShape
  infer_instance

private theorem fiveShapeNoProfile :
    ∀ i : Fin 14, ¬ FiveHubSimpleProfile (fiveShape i) := by
  decide +kernel

theorem five_hub_triangle_free_profile_impossible
    (B : SimpleGraph (Fin 5)) [DecidableRel B.Adj]
    (hTri : AtlasTriangleFree B) : ¬ FiveHubSimpleProfile B := by
  classical
  intro hProfile
  obtain ⟨Q,hQ,hIso⟩ := atlasEightCover5 B hTri
  obtain ⟨iso⟩ := hIso
  letI : DecidableRel Q.Adj := fun x y =>
    decidable_of_iff (B.Adj (iso.symm x) (iso.symm y)) (by
      constructor
      · intro h
        have hr := (iso.map_rel_iff (a := iso.symm x) (b := iso.symm y)).2 h
        have hx : iso (iso.symm x) = x := RelIso.apply_symm_apply iso x
        have hy : iso (iso.symm y) = y := RelIso.apply_symm_apply iso y
        rw [hx, hy] at hr
        exact hr
      · intro h
        have hr : Q.Adj (iso (iso.symm x)) (iso (iso.symm y)) := by
          have hx : iso (iso.symm x) = x := RelIso.apply_symm_apply iso x
          have hy : iso (iso.symm y) = y := RelIso.apply_symm_apply iso y
          rw [hx, hy]
          exact h
        exact (iso.map_rel_iff (a := iso.symm x) (b := iso.symm y)).1 hr)
  have hQProfile : FiveHubSimpleProfile Q := by
    constructor
    · intro y
      have hN : (Finset.univ.filter (fun z => Q.Adj y z)) =
          (Finset.univ.filter (fun x => B.Adj (iso.symm y) x)).map iso.toEquiv.toEmbedding := by
        ext z
        simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hz
          refine ⟨iso.symm z, ?_, ?_⟩
          · have hrel : Q.Adj y z ↔ B.Adj (iso.symm y) (iso.symm z) := by
              constructor
              · intro h
                have hr : Q.Adj (iso (iso.symm y)) (iso (iso.symm z)) := by
                  have hy : iso (iso.symm y) = y := RelIso.apply_symm_apply iso y
                  have hz : iso (iso.symm z) = z := RelIso.apply_symm_apply iso z
                  rw [hy, hz]
                  exact h
                exact (iso.map_rel_iff (a := iso.symm y) (b := iso.symm z)).1 hr
              · intro h
                have hr := (iso.map_rel_iff (a := iso.symm y) (b := iso.symm z)).2 h
                have hy : iso (iso.symm y) = y := RelIso.apply_symm_apply iso y
                have hz : iso (iso.symm z) = z := RelIso.apply_symm_apply iso z
                rw [hy, hz] at hr
                exact hr
            exact hrel.mp hz
          · simp
        · rintro ⟨x,hx,rfl⟩
          have hrel : Q.Adj y (iso x) ↔ B.Adj (iso.symm y) x := by
            constructor
            · intro h
              have hr : Q.Adj (iso (iso.symm y)) (iso x) := by
                have hy : iso (iso.symm y) = y := RelIso.apply_symm_apply iso y
                rw [hy]
                exact h
              exact (iso.map_rel_iff (a := iso.symm y) (b := x)).1 hr
            · intro h
              have hr := (iso.map_rel_iff (a := iso.symm y) (b := x)).2 h
              have hy : iso (iso.symm y) = y := RelIso.apply_symm_apply iso y
              rw [hy] at hr
              exact hr
          exact hrel.mpr hx
      change 1 ≤ (Finset.univ.filter (fun z => Q.Adj y z)).card ∧
        (Finset.univ.filter (fun z => Q.Adj y z)).card ≤ 2
      rw [hN, card_map]
      exact hProfile.1 (iso.symm y)
    · intro y
      obtain ⟨a,b,c,hab,hac,hbc,hya,hyb,hyc,hna,hnb,hnc⟩ := hProfile.2 (iso.symm y)
      refine ⟨iso a, iso b, iso c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; apply hab; exact iso.injective h
      · intro h; apply hac; exact iso.injective h
      · intro h; apply hbc; exact iso.injective h
      · intro h; apply hya
        calc iso.symm y = iso.symm (iso a) := congrArg iso.symm h
             _ = a := RelIso.symm_apply_apply iso a
      · intro h; apply hyb
        calc iso.symm y = iso.symm (iso b) := congrArg iso.symm h
             _ = b := RelIso.symm_apply_apply iso b
      · intro h; apply hyc
        calc iso.symm y = iso.symm (iso c) := congrArg iso.symm h
             _ = c := RelIso.symm_apply_apply iso c
      · intro h
        exact hna ((iso.map_rel_iff (a := a) (b := b)).mp h)
      · intro h
        exact hnb ((iso.map_rel_iff (a := a) (b := c)).mp h)
      · intro h
        exact hnc ((iso.map_rel_iff (a := b) (b := c)).mp h)
  have hRep : Q ∈ atlasGraphList (n := 5) (m := 14) atlasLevel5Rows := by
    simpa [atlasEightReps5] using hQ
  obtain ⟨i,hi,hQi⟩ := List.mem_map.mp hRep
  have hBad : FiveHubSimpleProfile (fiveShape i) := by
    simpa [fiveShape,hQi] using hQProfile
  exact fiveShapeNoProfile i hBad

#print axioms five_hub_triangle_free_profile_impossible

end Erdos151.Order67
