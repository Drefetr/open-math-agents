import Order67ElevenAnchorGlobalCheck
import Order67ElevenAnchorReplayUnique
import Order67ElevenAnchorReplayDegree
import Order67ElevenAnchorTupleNumericBudget

/-! Every physical eleven-anchor configuration passes the global mask checks. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_global_unique_set_eq {z : Nat} (anchor : Fin 11 → Nat) (k : Fin 11) :
    elevenGlobalUniqueSet (z := z) anchor k = elevenReplayUnique (z := z) anchor k := by
  ext i
  simp [elevenGlobalUniqueSet, elevenReplayUnique, eleven_all_fin_iff]
  intro ha
  constructor
  · intro h
    intro l hl
    exact (h l).resolve_left hl
  · intro h
    intro l
    by_cases hl : l = k
    · exact Or.inl hl
    · exact Or.inr (h l hl)

open Classical in
theorem eleven_anchor_actual_global_candidate_check
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67)))
    (e : ∀ k : Fin 11, Fin ((privateGroup (G := G) I (g k).1).card) ≃
      (privateGroup (G := G) I (g k).1 : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    let p := fun k => (privateGroup (G := G) I (g k).1).card
    let anchor := fun k => elevenAnchorLinkMask f (g k).1
    elevenGlobalCandidateCheck (elevenResidualRow B) B.edgeFinset.card p anchor = true := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let p := fun k => (privateGroup (G := G) I (g k).1).card
  let anchor := fun k => elevenAnchorLinkMask f (g k).1
  have hCoverage : elevenGlobalCoverageCheck (z := z) anchor = true := by
    unfold elevenGlobalCoverageCheck
    apply (eleven_all_fin_iff _ _).mpr
    intro i
    apply (eleven_any_fin_iff _ _).mpr
    obtain ⟨a,ha,hbit⟩ := eleven_anchor_mask_coverage hLocal f i
    obtain ⟨k,hk⟩ := g.surjective ⟨a,ha⟩
    refine ⟨k, ?_⟩
    have heq : (g k).1 = a := congrArg Subtype.val hk
    simpa [anchor, heq] using hbit
  have hUnique : elevenGlobalUniqueCheck (elevenResidualRow B) p anchor = true := by
    unfold elevenGlobalUniqueCheck
    apply (eleven_all_fin_iff _ _).mpr
    intro k
    have hBounds := eleven_anchor_replay_unique_bounds hG hNo14 hI hLocal hSize f g k
    have hClique := eleven_anchor_replay_unique_clique hLocal f g k
    dsimp only at hBounds hClique
    have hUClique : elevenAnchorCliqueCheck (elevenResidualRow B)
        (rootMaskCode (elevenGlobalUniqueSet (z := z) anchor k)) = true := by
      apply (eleven_anchor_clique_check_iff _ _).mpr
      intro i hi l hl hne
      apply (eleven_residual_row_bit B i l).mpr
      rw [maskFinset_rootMaskCode, eleven_global_unique_set_eq] at hi hl
      exact hClique hi hl hne
    have hUBounds : p k + (elevenGlobalUniqueSet (z := z) anchor k).card ≤ 3 ∧
        (elevenGlobalUniqueSet (z := z) anchor k).card ≤ 2 ∧
        (p k = 2 → (elevenGlobalUniqueSet (z := z) anchor k).card ≤ 1) ∧
        (p k = 3 → (elevenGlobalUniqueSet (z := z) anchor k).card = 0) := by
      rw [eleven_global_unique_set_eq]
      exact hBounds
    change (decide (p k + (elevenGlobalUniqueSet (z := z) anchor k).card ≤ 3 ∧
      (elevenGlobalUniqueSet (z := z) anchor k).card ≤ 2 ∧
      (p k = 2 → (elevenGlobalUniqueSet (z := z) anchor k).card ≤ 1) ∧
      (p k = 3 → (elevenGlobalUniqueSet (z := z) anchor k).card = 0)) &&
      elevenAnchorCliqueCheck (elevenResidualRow B)
        (rootMaskCode (elevenGlobalUniqueSet (z := z) anchor k))) = true
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hUBounds, hUClique⟩
  have hDegree : elevenGlobalDegreeCheck (elevenResidualRow B) p anchor = true := by
    unfold elevenGlobalDegreeCheck
    apply (eleven_all_fin_iff _ _).mpr
    intro i
    have h := eleven_anchor_replay_degree_capacity hG hNo14 hI hSize f g i
    dsimp only at h
    simpa [p, anchor, B, j] using h
  have hBudget : elevenGlobalBudgetCheck (elevenResidualRow B) B.edgeFinset.card p anchor = true := by
    have h := eleven_anchor_numeric_local_minima_budget hG hNo14 hI hLocal hSize f g e
    dsimp only at h
    simpa [elevenGlobalBudgetCheck, p, anchor, B, j] using h
  change elevenGlobalCandidateCheck (elevenResidualRow B) B.edgeFinset.card p anchor = true
  simp only [elevenGlobalCandidateCheck, Bool.and_eq_true]
  exact ⟨⟨⟨hCoverage, hUnique⟩, hDegree⟩, hBudget⟩

end Erdos151.Order67
