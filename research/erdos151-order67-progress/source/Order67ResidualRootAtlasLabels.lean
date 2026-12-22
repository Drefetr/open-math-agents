import Order67ResidualDensityRootAtlas
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Convert the checked atlas coverage into labels of actual root sides. -/
namespace Erdos151.Order67

open Finset SimpleGraph

theorem residual_root_side_labels {n k count : Nat} {X : SimpleGraph (Fin n)} [DecidableRel X.Adj]
    (hX : X.CliqueFree 4) (hXc : Xᶜ.CliqueFree 4) (v : Fin n)
    (hSize : (X.neighborFinset v).card = k)
    (level : Array (Array Nat)) (good : List Nat)
    (hCover : ∀ B : SimpleGraph (Fin k), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin count, i.val ∈ good ∧
        Nonempty (B ≃g atlasGraphOfRows (n := k) (level[i.val]?.getD #[]))) :
    ∃ i : Fin count, i.val ∈ good ∧ ∃ e : Fin k ≃ X.neighborFinset v,
      ∀ a b, X.Adj (e a).val (e b).val ↔ (atlasGraphOfRows (level[i.val]?.getD #[])).Adj a b := by
  let N := X.neighborFinset v
  let f : Fin k ≃ N := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hSize)).symm
  let e : Fin k ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := X.comap e
  have hTri : AtlasTriangleFree B := by
    intro a b c hab hbc hca
    have hcl : X.IsNClique 3 ({e a, e b, e c} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨e a, e b, e c, hab, X.adj_symm hca, hbc, rfl⟩
    apply hX _ (hcl.insert (a := v) ?_)
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (X.mem_neighborFinset _ _).mp (f a).property
    · exact (X.mem_neighborFinset _ _).mp (f b).property
    · exact (X.mem_neighborFinset _ _).mp (f c).property
  have hFree : Bᶜ.CliqueFree 4 :=
    hXc.comap (Embedding.complEquiv (Embedding.comap e X)).isContained
  obtain ⟨i, hi, ⟨iso⟩⟩ := hCover B hTri hFree
  refine ⟨i, hi, iso.symm.toEquiv.trans f, fun a b => ?_⟩
  exact iso.symm.map_rel_iff

theorem residual_nonneighbor_atlas_labels {n s count : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n)
    (hSize : (Gᶜ.neighborFinset v).card = s) (level : Array (Array Nat)) (good : List Nat)
    (hCover : ∀ B : SimpleGraph (Fin s), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin count, i.val ∈ good ∧ Nonempty (B ≃g atlasGraphOfRows (n := s) (level[i.val]?.getD #[]))) :
    ∃ i : Fin count, i.val ∈ good ∧ ∃ e : Fin s ≃ Gᶜ.neighborFinset v,
      ∀ a b, G.Adj (e a).val (e b).val ↔ (atlasGraphOfRows (level[i.val]?.getD #[]))ᶜ.Adj a b := by
  obtain ⟨i, hi, e, he⟩ := residual_root_side_labels hGc (by simpa only [compl_compl] using hG)
    v hSize level good hCover
  refine ⟨i, hi, e, ?_⟩
  intro a b
  obtain rfl | hab := eq_or_ne a b
  · simp
  have hne : (e a).val ≠ (e b).val := Subtype.val_injective.ne (e.injective.ne hab)
  have h := he a b
  rw [compl_adj, and_iff_right hne] at h
  rw [compl_adj, and_iff_right hab]
  simpa only [not_not] using not_congr h

/-- Label the two sides of the root independently with the checked atlases. -/
theorem residual_root_atlas_labels {n s d countS countN : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (v : Fin n) (hDegree : G.degree v = d) (hn : n = s + d + 1)
    (levelS levelN : Array (Array Nat)) (goodS goodN : List Nat)
    (hCoverS : ∀ B : SimpleGraph (Fin s), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin countS, i.val ∈ goodS ∧
        Nonempty (B ≃g atlasGraphOfRows (n := s) (levelS[i.val]?.getD #[])))
    (hCoverN : ∀ B : SimpleGraph (Fin d), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin countN, i.val ∈ goodN ∧
        Nonempty (B ≃g atlasGraphOfRows (n := d) (levelN[i.val]?.getD #[]))) :
    ∃ (iS : Fin countS) (iN : Fin countN), iS.val ∈ goodS ∧ iN.val ∈ goodN ∧
      ∃ (eS : Fin s ≃ Gᶜ.neighborFinset v) (eN : Fin d ≃ G.neighborFinset v),
        (∀ a b, G.Adj (eS a).val (eS b).val ↔
          (atlasGraphOfRows (levelS[iS.val]?.getD #[]))ᶜ.Adj a b) ∧
        (∀ a b, G.Adj (eN a).val (eN b).val ↔
          (atlasGraphOfRows (levelN[iN.val]?.getD #[])).Adj a b) := by
  have hSSize : (Gᶜ.neighborFinset v).card = s := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hDegree]
    omega
  obtain ⟨iS, hiS, eS, hS⟩ := residual_nonneighbor_atlas_labels hG hGc v hSSize levelS goodS hCoverS
  have hNSize : (G.neighborFinset v).card = d := by rw [G.card_neighborFinset_eq_degree, hDegree]
  obtain ⟨iN, hiN, eN, hN⟩ := residual_root_side_labels hG hGc v hNSize levelN goodN hCoverN
  exact ⟨iS, iN, hiS, hiN, eS, eN, hS, hN⟩

end Erdos151.Order67
